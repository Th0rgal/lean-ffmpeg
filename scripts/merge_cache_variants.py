"""Combine the checked Linux and macOS scopes into one immutable tree manifest."""

import json
from pathlib import Path
import re
import struct
import subprocess
import sys


def pack_actions(path):
    with path.open('rb') as stream:
        if stream.read(8) not in (b'TLPK\0\0\0\2', b'TLPK\0\0\0\3'):
            raise ValueError(f'Unexpected pack format in {path}')
        (size,) = struct.unpack('<Q', stream.read(8))
        if size > 256 * 1024**2 or size + 16 > path.stat().st_size:
            raise ValueError(f'Invalid pack header size in {path}')
        header = json.loads(stream.read(size))
    keys = set()
    for action in header['actions']:
        key = action['action_key']
        if action['kind'] != 'module_unit' or action['trust_domain'] != 'trusted' or not re.fullmatch('[0-9a-f]{64}', key):
            raise ValueError(f'Unexpected action in {path}')
        keys.add(key)
    return keys


def merge(stage, repo):
    def revision(ref):
        return subprocess.check_output(['git', 'rev-parse', ref], text=True).strip()

    identity = dict(repo=repo, commit=revision('HEAD'), tree=revision('HEAD^{tree}'), project='')
    variants = []
    replays = set()
    for platform in ('Linux-X64', 'macOS-ARM64'):
        directory = stage / f'lean-ffmpeg-modules-{platform}'
        receipt = json.loads((directory / 'scope.json').read_text())
        if any(receipt.get(k) != v for k, v in identity.items()):
            raise ValueError(f'{platform} receipt belongs to a different checkout')
        keys = pack_actions(directory / 'lean-ffmpeg.tlpack')
        if not keys or keys != set(receipt['actions']):
            raise ValueError(f'{platform} pack does not exactly match its build scope')
        variants.append(keys)
        replays.update(receipt['replay_digests'])
        print(f'{platform} staged {len(keys)} verified actions')
    linux, macos = variants
    if not linux - macos or not macos - linux:
        raise ValueError('Both supported compiler platforms must contribute their own actions')
    combined = dict(identity, actions=sorted(linux | macos), replay_digests=sorted(replays))
    (stage / 'scope.json').write_text(json.dumps(combined) + '\n')


if __name__ == '__main__':
    merge(Path(sys.argv[1]), sys.argv[2])
