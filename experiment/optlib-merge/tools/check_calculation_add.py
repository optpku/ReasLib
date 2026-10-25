#!/usr/bin/env python3
"""Check the Calculation additive batch serially, without lake build or ledger promotion.

Default: compile all ReasLib core modules and the root, then certificate consumers.
--certificates-only reuses core-results.json only if every source hash still matches.
Dependencies must already be present at the lake-manifest.json revisions.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[3]
LOGS = ROOT / 'experiment/optlib-merge/runtime'
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)', re.M)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(path, output=None):
    cmd = ['lake', 'env', 'lean', '-DrelaxedAutoImplicit=false']
    if output:
        dest = ROOT / '.lake/build/lib/lean' / (str(Path(path).with_suffix('')) + '.olean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        cmd += ['-o', str(dest.relative_to(ROOT))]
    cmd.append(path)
    log = LOGS / (path.replace('/', '_').removesuffix('.lean') + '.log')
    start = time.monotonic()
    with log.open('w') as stream:
        code = subprocess.call(cmd, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    record = {'path': path, 'sha256': sha(ROOT/path), 'command': cmd, 'exit_code': code,
              'seconds': round(time.monotonic()-start, 3), 'log': str(log.relative_to(ROOT)),
              'log_sha256': sha(log)}
    print(path, code, flush=True)
    if code:
        raise RuntimeError(log.read_text())
    return record

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificates-only', action='store_true')
    args = parser.parse_args()
    assert subprocess.check_output(['git', 'branch', '--show-current'], cwd=ROOT, text=True).strip() == 'optlib-merge'
    LOGS.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT, text=True).strip()
    assert 'version 4.30.0' in version, version
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    for pkg in manifest['packages']:
        rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT/'.lake/packages'/pkg['name'], text=True).strip()
        assert rev == pkg['rev'], pkg['name']
    modules = {str(p.relative_to(ROOT).with_suffix('')).replace('/', '.'): p for p in sorted((ROOT/'ReasLib').rglob('*.lean'))}
    expected = {str(p.relative_to(ROOT)) for p in modules.values()} | {'ReasLib.lean'}
    if args.certificates_only:
        core = json.loads((LOGS/'core-results.json').read_text())
        assert {r['path'] for r in core} == expected
        for r in core:
            assert r['exit_code'] == 0 and r['sha256'] == sha(ROOT/r['path']), r['path']
    else:
        ordered, seen = [], set()
        def visit(m):
            if m in seen: return
            seen.add(m)
            for dep in IMPORT.findall(modules[m].read_text()):
                if dep in modules: visit(dep)
            ordered.append(m)
        for m in modules: visit(m)
        core = [check(str(modules[m].relative_to(ROOT)), output=True) for m in ordered]
        core.append(check('ReasLib.lean', output=True))
        (LOGS/'core-results.json').write_text(json.dumps(core, indent=2)+'\n')
    certs = [check('experiment/optlib-merge/tests/CalculationAddRecovery.lean'),
             check('experiment/optlib-merge/tests/CalculationAddSmoke.lean')]
    plan = json.loads((ROOT/'experiment/optlib-merge/docs/batches/calculation-add-plan.json').read_text())
    text = (ROOT/'experiment/optlib-merge/tests/CalculationAddRecovery.lean').read_text()
    text += '\nset_option pp.universes true\nset_option pp.explicit true\nset_option pp.fullNames true\n'
    expected_names = set()
    for m in plan['mapping']:
        for name in [m['target_name'], 'OptlibRecovery.CalculationAdd.'+m['source_name']]:
            expected_names.add(name)
            text += f'#check @{name}\n#print axioms {name}\n'
    audit = LOGS/'add-audit.lean'
    audit.write_text(text)
    certs.append(check(str(audit.relative_to(ROOT))))
    output = (ROOT/certs[-1]['log']).read_text()
    matches = list(re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output))
    assert {m[1] for m in matches} == expected_names and len(matches) == len(expected_names) == 64
    contracts, start = [], 0
    for m in matches:
        axioms = [re.sub(r'\.\{[^}]*\}', '', x.strip()) for x in m[2].split(',') if x.strip()]
        assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, (m[1], axioms)
        contracts.append({'declaration': m[1], 'type_display': output[start:m.start()].strip(), 'axioms': axioms})
        start = m.end()
    result = {'lean_version': version, 'manifest_sha256': sha(ROOT/'lake-manifest.json'),
              'core': core, 'certificate_checks': certs, 'contracts_and_axioms': contracts,
              'source_recovery_scope': 'Original source headers/context transported to Lean 4.30; Lean 4.13 elaborated export remains pending.',
              'regression_scope': 'All ReasLib core modules + root and additive batch consumers. Books and remaining Optlib files are not compiled.'}
    (LOGS/'calculation-add-results.json').write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
    print(f'PASS: {len(core)} core/root compilations, 32 recovery proofs, 8 smoke examples, 64 axiom audits.')

if __name__ == '__main__':
    main()
