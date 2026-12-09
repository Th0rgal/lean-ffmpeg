"""Combine the checked Linux and macOS scopes into one immutable tree manifest."""

import json
from pathlib import Path
import re
import struct
import subprocess
import sys


def read_header(stream):
    if stream.read(8) not in (b'TLPK\0\0\0\2', b'TLPK\0\0\0\3'):
        raise ValueError('Unexpected portable pack signature')
    (size,) = struct.unpack('<Q', stream.read(8))
    if size > 256 * 1024**2:
        raise ValueError('Portable pack header is too large')
    raw = stream.read(size)
    if len(raw) != size:
        raise ValueError('Truncated portable pack header')
    return json.loads(raw)


def pack_actions(path):
    with path.open('rb') as raw:
        compressed = raw.read(4) == bytes.fromhex('28b52ffd')
        raw.seek(0)
        if compressed:
            # Read the header only. The cache client verifies the entire pack on import.
            with subprocess.Popen(['zstd', '-qdc', '--', str(path)], stdout=subprocess.PIPE) as decoder:
                try:
                    header = read_header(decoder.stdout)
                finally:
                    decoder.stdout.close()
                    decoder.terminate()
        else:
            header = read_header(raw)
    keys = set()
    for action in header['actions']:
        key = action['action_key']
        if action['kind'] != 'module_unit' or action['trust_domain'] != 'trusted' or not re.fullmatch('[0-9a-f]{64}', key):
            raise ValueError(f'Unexpected action in {path}')
        keys.add(key)
    return keys


def identity_for(repo):
    def revision(ref):
        return subprocess.check_output(['git', 'rev-parse', ref], text=True).strip()

    return dict(repo=repo, commit=revision('HEAD'), tree=revision('HEAD^{tree}'), project='')


def verify(directory, identity):
    receipt = json.loads((directory / 'scope.json').read_text())
    if any(receipt.get(k) != v for k, v in identity.items()):
        raise ValueError(f'{directory.name} receipt belongs to a different checkout')
    keys = pack_actions(directory / 'lean-ffmpeg.tlpack')
    if not keys or keys != set(receipt['actions']):
        raise ValueError(f'{directory.name} pack does not exactly match its build scope')
    print(f'{directory.name} staged {len(keys)} verified actions')
    return keys, receipt['replay_digests']


def merge(stage, repo):
    identity = identity_for(repo)
    variants = []
    replays = set()
    for platform in ('Linux-X64', 'macOS-ARM64'):
        keys, replay_digests = verify(stage / f'lean-ffmpeg-modules-{platform}', identity)
        variants.append(keys)
        replays.update(replay_digests)
    linux, macos = variants
    if not linux - macos or not macos - linux:
        raise ValueError('Both supported compiler platforms must contribute their own actions')
    combined = dict(identity, actions=sorted(linux | macos), replay_digests=sorted(replays))
    (stage / 'scope.json').write_text(json.dumps(combined) + '\n')


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['verify', 'merge'])
    parser.add_argument('stage', type=Path)
    parser.add_argument('repo')
    args = parser.parse_args()
    if args.command == 'verify':
        verify(args.stage, identity_for(args.repo))
    else:
        merge(args.stage, args.repo)
