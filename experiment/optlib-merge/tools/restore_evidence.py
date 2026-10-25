"""Restore losslessly archived JSON receipts; never extract arbitrary tar paths.

Usage: python3 experiment/optlib-merge/tools/restore_evidence.py [--verify-only]
Historical acceptance also needs its recorded Git objects and ignored runtime inputs.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import tarfile
import tempfile


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def restore(root, verify_only=False):
    root = Path(root).resolve()
    index = json.loads((root / 'experiment/optlib-merge/docs/evidence-index.json').read_text())
    archive = root / index['archive']['path']
    if digest(archive) != index['archive']['sha256']:
        raise ValueError('Archive checksum mismatch')
    entries = {e['path']: e for e in index['entries']}
    if len(entries) != len(index['entries']):
        raise ValueError('Duplicate index paths')
    count = 0
    with tarfile.open(archive, 'r:gz') as tf:
        members = tf.getmembers()
        if len(members) != len(entries) or {m.name for m in members} != set(entries):
            raise ValueError('Archive members do not match the index')
        for member in members:
            name = PurePosixPath(member.name)
            if (not member.isfile() or name.is_absolute() or '..' in name.parts
                    or not member.name.startswith('experiment/optlib-merge/docs/')
                    or name.suffix != '.json'):
                raise ValueError('Unexpected archive member')
            dest = root.joinpath(*name.parts)
            if dest.is_symlink() or dest.resolve() != dest:
                raise ValueError('Symlink traversal is forbidden')
            expected = entries[member.name]
            if member.size != expected['bytes']:
                raise ValueError('Member size mismatch')
            if dest.exists() and digest(dest) != expected['sha256']:
                raise ValueError('Refusing to overwrite changed receipt: ' + member.name)
            h = hashlib.sha256()
            stream = tf.extractfile(member)
            # First verify every byte. No filesystem mutation in verification mode.
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                h.update(chunk)
            if h.hexdigest() != expected['sha256']:
                raise ValueError('Member checksum mismatch')
            if not verify_only and not dest.exists():
                dest.parent.mkdir(parents=True, exist_ok=True)
                fd, tmp = tempfile.mkstemp(prefix='.restore-', dir=dest.parent)
                try:
                    with os.fdopen(fd, 'wb') as out, tf.extractfile(member) as src:
                        for chunk in iter(lambda: src.read(1024 * 1024), b''):
                            out.write(chunk)
                    if digest(Path(tmp)) != expected['sha256']:
                        raise ValueError('Written checksum mismatch')
                    os.chmod(tmp, 0o644)
                    os.replace(tmp, dest)
                finally:
                    if os.path.exists(tmp):
                        os.unlink(tmp)
            count += 1
    return {'verified_receipts': count, 'verify_only': verify_only}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify-only', action='store_true')
    args = parser.parse_args()
    print(json.dumps(restore(Path(__file__).resolve().parents[3], args.verify_only)))
