#!/usr/bin/env python3
"""Compile a fixed original source closure under Lean 4.13 and export its contracts.

Usage: check_source_file.py SOURCE_PROJECT ORIGINAL_CHECKOUT Optlib/path.lean
No network requests or target-state promotion. Snapshots must already be frozen
in docs/contracts and the original checkout must match the immutable inventory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'experiment/optlib-merge'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source_project', type=Path)
    parser.add_argument('original_checkout', type=Path)
    parser.add_argument('relative_source')
    parser.add_argument('--name-map', type=Path, help='Reviewed source-ID to actual qualified original elaborated name, including namespaced or anonymous declarations')
    parser.add_argument('--label', help='Unique safe export label for sources sharing a filename, e.g. BCDScheme')
    parser.add_argument('--snapshot', type=Path, help='Explicit frozen snapshot path, relative to the target checkout or absolute')
    args = parser.parse_args()
    label = args.label or Path(args.relative_source).stem
    assert re.fullmatch(r'[A-Za-z0-9_-]+', label), 'Unsafe export label'

    environment = args.source_project.resolve()
    original = args.original_checkout.resolve()
    assert environment != original and ROOT not in (environment, original)
    assert subprocess.check_output(['git', 'branch', '--show-current'], cwd=ROOT, text=True).strip() == 'optlib-merge'
    inventory = json.loads((BASE/'docs/source-inventory.json').read_text())
    ledger = json.loads((BASE/'docs/merge-list.json').read_text())
    pinned = json.loads((BASE/'docs/batches/calculation-source-4.13-plan.json').read_text())
    assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=original, text=True).strip() == inventory['source_commit']
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--untracked-files=no'], cwd=original, text=True).strip()
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=environment, text=True).strip()
    assert 'version 4.13.0' in version
    pins = {p['name']: p['rev'] for p in json.loads((environment/'lake-manifest.json').read_text())['packages']}
    assert pins == {p['name']: p['rev'] for p in pinned['mathematical_dependency_pins']}
    for name, rev in pins.items():
        assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=environment/'.lake/packages'/name, text=True).strip() == rev
    files = {f['path']: f for f in inventory['files']}
    modules = {f['module']: f['path'] for f in files.values()}
    requested = files[args.relative_source]
    snapshot = (args.snapshot if args.snapshot.is_absolute() else ROOT/args.snapshot) if args.snapshot else BASE/'docs/contracts'/(Path(args.relative_source).stem+'.source.lean.txt')
    assert sha(snapshot) == requested['sha256']
    ordered, seen = [], set()
    def visit(relative):
        if relative in seen:
            return
        seen.add(relative)
        for module in files[relative]['optlib_imports']:
            visit(modules[module])
        assert sha(original/relative) == files[relative]['sha256'], relative
        ordered.append(relative)
    visit(args.relative_source)
    logs = BASE/'runtime/source-4.13'/label
    logs.mkdir(parents=True, exist_ok=True)
    checks = []
    def execute(command, log_name):
        log = logs/log_name
        start = time.monotonic()
        with log.open('w') as stream:
            code = subprocess.call(command, cwd=environment, stdout=stream, stderr=subprocess.STDOUT)
        record = {'command': command, 'exit_code': code, 'seconds': round(time.monotonic()-start,3),
                  'log': str(log.relative_to(ROOT)), 'log_sha256': sha(log)}
        print(log_name, code, flush=True)
        if code:
            raise RuntimeError(log.read_text()[-8000:])
        checks.append(record)
    for relative in ordered:
        target = environment/relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original/relative, target)
        output = Path('.lake/build/lib')/Path(relative).with_suffix('.olean')
        (environment/output).parent.mkdir(parents=True, exist_ok=True)
        execute(['lake', 'env', 'lean', '-o', str(output), relative], Path(relative).stem+'-compile.log')
    rows = [r for r in ledger['entries'] if r['source']['path'] == args.relative_source]
    assert rows
    name_map = json.loads(args.name_map.read_text()) if args.name_map else {}
    assert set(name_map) <= {r['id'] for r in rows}
    names = {r['id']: name_map.get(r['id'], r['source']['name_token']) for r in rows}
    assert all(names.values()), 'Resolve anonymous generated names explicitly first'
    assert all(re.fullmatch(r"[A-Za-z_\u0080-\uffff][A-Za-z0-9_.'\u0080-\uffff]*", n) for n in names.values())
    # Private declarations are visible only in their defining module. Re-elaborate
    # the identical frozen body in the audit module before appending directives.
    has_private = any(r['source']['source_line'].lstrip().startswith('private ') for r in rows)
    prefix = snapshot.read_text() + "\n" if has_private else f"import {requested['module']}\n"
    text = prefix + f"set_option pp.universes true\nset_option pp.explicit true\nset_option pp.fullNames true\nset_option pp.maxSteps 1000000\nset_option pp.deepTerms true\nset_option pp.proofs true\n"
    for row in rows:
        name = names[row['id']]
        text += f'#check @{name}\n#print axioms {name}\n'
    for row in rows:
        if row['source']['kind'] in ('class','structure','def','instance'):
            sid = row['id']
            text += f'#eval IO.println "BEGIN_DATA_{sid}"\n#print {names[sid]}\n#eval IO.println "END_DATA_{sid}"\n'
    probe = environment/'ExportOriginal.lean'
    probe.write_text(text)
    execute(['lake', 'env', 'lean', probe.name], 'export.log')
    output = (logs/'export.log').read_text()
    assert '⋯' not in output, 'Elided type export is not a complete contract; increase printer limits'
    contracts, position = [], 0
    for row in rows:
        name = names[row['id']]
        internal = "_private.ExportOriginal.0." + name if row['source']['source_line'].lstrip().startswith('private ') else name
        pattern = re.escape("'"+internal+"'")+r' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)'
        match = re.search(pattern, output[position:])
        assert match, name
        axioms = [re.sub(r'\.\{[^}]*\}', '', x.strip()) for x in (match[1] or '').split(',') if x.strip()]
        assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, (name,axioms)
        contracts.append({'source_id': row['id'], 'name': name, 'kind': row['source']['kind'],
            'elaborated_type_display': output[position:position+match.start()].strip(), 'axioms': axioms})
        position += match.end()
    data_declarations = []
    for row in rows:
        if row['source']['kind'] in ('class','structure','def','instance'):
            sid = row['id']
            match = re.search(r'BEGIN_DATA_'+sid+r'\n(.*?)\nEND_DATA_'+sid, output, re.S)
            assert match, sid
            data_declarations.append({'source_id':sid,'declaration':names[sid], 'body_display':match[1]})
    result = {'source_commit': inventory['source_commit'], 'source_path': args.relative_source,
        'source_sha256': requested['sha256'], 'lean_version': version,
        'export_strategy': 'identical_frozen_body_with_appended_checks' if has_private else 'import_original_module',
        'mathematical_dependency_pins': pinned['mathematical_dependency_pins'],
        'resolved_source_names': names, 'data_declarations': data_declarations,
        'name_map_sha256': sha(args.name_map) if args.name_map else None,
        'compiled_original_closure': ordered, 'checks': checks, 'contracts': contracts,
        'scope': 'Original source closure compiled under pinned Lean 4.13; this is not target recovery or independent cross-version acceptance.'}
    destination = BASE/'runtime'/(label.lower()+'-source-4.13-contracts.json')
    destination.write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
    print('PASS:', len(contracts), 'original contracts exported;', destination, flush=True)


if __name__ == '__main__':
    main()
