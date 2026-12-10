import json
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest

from scripts.merge_cache_variants import merge


class CacheVariantTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.stage = Path(temporary.name)
        self.identity = dict(repo='example/project', project='')
        for name, ref in [('commit', 'HEAD'), ('tree', 'HEAD^{tree}')]:
            self.identity[name] = subprocess.check_output(['git', 'rev-parse', ref], text=True).strip()

    def variant(self, platform, key, **changes):
        directory = self.stage / f'lean-ffmpeg-modules-{platform}'
        directory.mkdir()
        receipt = dict(self.identity, actions=[key], replay_digests=[])
        receipt.update(changes)
        (directory / 'scope.json').write_text(json.dumps(receipt))
        entry = dict(action_key=key, kind='module_unit', trust_domain='trusted')
        header = json.dumps(dict(actions=[entry])).encode()
        (directory / 'lean-ffmpeg.tlpack').write_bytes(b'TLPK\0\0\0\2' + struct.pack('<Q', len(header)) + header)

    def test_platform_union_contains_both_compiler_keys(self):
        self.variant('Linux-X64', '1' * 64)
        self.variant('macOS-ARM64', '2' * 64)
        pack = self.stage / 'lean-ffmpeg-modules-macOS-ARM64/lean-ffmpeg.tlpack'
        pack.write_bytes(subprocess.check_output(['zstd', '-q', '-c', '--', str(pack)]))
        merge(self.stage, self.identity['repo'])
        self.assertEqual(json.loads((self.stage / 'scope.json').read_text())['actions'], ['1' * 64, '2' * 64])

    def test_same_variant_cannot_stand_in_for_two_platforms(self):
        self.variant('Linux-X64', '1' * 64)
        self.variant('macOS-ARM64', '1' * 64)
        with self.assertRaisesRegex(ValueError, 'both|Both'):
            merge(self.stage, self.identity['repo'])

    def test_receipt_must_match_pack_and_checkout(self):
        self.variant('Linux-X64', '1' * 64, actions=['f' * 64])
        with self.assertRaisesRegex(ValueError, 'build scope'):
            merge(self.stage, self.identity['repo'])
        self.variant('macOS-ARM64', '2' * 64, tree='0' * 40)
        path = self.stage / 'lean-ffmpeg-modules-Linux-X64/scope.json'
        receipt = json.loads(path.read_text())
        receipt['actions'] = ['1' * 64]
        path.write_text(json.dumps(receipt))
        with self.assertRaisesRegex(ValueError, 'checkout'):
            merge(self.stage, self.identity['repo'])
