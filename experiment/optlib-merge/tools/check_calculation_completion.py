#!/usr/bin/env python3
"""Validate the remaining Calculation declarations serially without lake build.

Reuse prior core records only at exact source hashes; compile the changed modules
and entry, rerun all Calculation recovery/usage certificates and selected Books,
then export full target types and allowed axioms. No ledger state is promoted.
"""
import json
import re
import subprocess

from check_calculation_add import ROOT, LOGS, sha, check

BASE = ROOT / 'experiment/optlib-merge'
PLAN = BASE / 'docs/batches/calculation-completion-plan.json'


def main():
    assert subprocess.check_output(['git', 'branch', '--show-current'], cwd=ROOT, text=True).strip() == 'optlib-merge'
    LOGS.mkdir(parents=True, exist_ok=True)
    plan = json.loads(PLAN.read_text())
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=ROOT, text=True).strip()
    assert 'version 4.30.0' in version
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    for package in manifest['packages']:
        rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT/'.lake/packages'/package['name'], text=True).strip()
        assert rev == package['rev'], package['name']
    original = json.loads((BASE/'docs/batches/calculation-source-4.13-contracts.json').read_text())
    assert original['source_commit'] == plan['source_commit']
    assert original['source_sha256'] == sha(BASE/'docs/contracts/Calculation.source.lean.txt')
    previous = json.loads((LOGS/'core-results.json').read_text())
    changed = set(plan['public_new']) | {'ReasLib.lean'}
    expected = {str(p.relative_to(ROOT)) for p in (ROOT/'ReasLib').rglob('*.lean')} | {'ReasLib.lean'}
    prior = [r for r in previous if r['path'] not in changed]
    assert {r['path'] for r in prior} == expected - changed
    for record in prior:
        assert record['exit_code'] == 0 and record['sha256'] == sha(ROOT/record['path']), record['path']
        assert '-DrelaxedAutoImplicit=false' in record['command']
    for owner, names in plan['public_new'].items():
        text = (ROOT/owner).read_text()
        assert sha(ROOT/owner) == plan['candidate_sha256'][owner]
        assert set(re.findall(r'^theorem\s+([^\s(]+)', text, re.M)) == set(names)
        assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom)\b', text), owner
    core = prior + [check(path, output=True) for path in plan['public_new']] + [check('ReasLib.lean', output=True)]
    (LOGS/'core-results.json').write_text(json.dumps(core, indent=2)+'\n')
    certificates = []
    contracts = []
    source_mappings = []
    batches = [
        ('Add', json.loads((BASE/'docs/batches/calculation-add-plan.json').read_text()), 8),
        ('SMul', json.loads((BASE/'docs/batches/calculation-smul-plan.json').read_text()), 7),
        ('Completion', plan, 8),
    ]
    for label, batch, examples in batches:
        recovery = f'experiment/optlib-merge/tests/Calculation{label}Recovery.lean'
        usage = f'experiment/optlib-merge/tests/Calculation{label}Smoke.lean'
        certificates += [check(recovery), check(usage)]
        if label == 'Completion':
            public = [n for values in batch['public_new'].values() for n in values]
            public += [n for values in batch['public_existing'].values() for n in values]
        else:
            public = sorted({r['target_name'] for r in batch['mapping']})
        recovered = ['OptlibRecovery.Calculation'+label+'.'+r['source_name'] for r in batch['mapping']]
        names = list(dict.fromkeys(public + recovered))
        text = (ROOT/recovery).read_text()
        assert len(re.findall(r'^example\b', (ROOT/usage).read_text(), re.M)) == examples
        text += '\nset_option pp.universes true\nset_option pp.explicit true\nset_option pp.fullNames true\n'
        for name in names:
            text += f'#check @{name}\n#print axioms {name}\n'
        audit = LOGS/f'completion-audit-{label.lower()}.lean'
        audit.write_text(text)
        record = check(str(audit.relative_to(ROOT)))
        certificates.append(record)
        output = (ROOT/record['log']).read_text()
        position = 0
        for name in names:
            pattern = re.escape("'"+name+"'") + r' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)'
            match = re.search(pattern, output[position:])
            assert match, name
            axioms = [re.sub(r'\.\{[^}]*\}', '', x.strip()) for x in (match[1] or '').split(',') if x.strip()]
            assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
            contracts.append({'declaration': name, 'type_display': output[position:position+match.start()].strip(), 'axioms': axioms})
            position += match.end()
        for mapping in batch['mapping']:
            source_mappings.append({'source_id': mapping['source_id'], 'source_name': mapping['source_name'],
                'recovery_declaration': 'OptlibRecovery.Calculation'+label+'.'+mapping['source_name'],
                'targets': mapping.get('targets', [{'declaration': mapping.get('target_name')}])})
    assert len(source_mappings) == len({r['source_id'] for r in source_mappings}) == 67
    assert {r['source_id'] for r in source_mappings} == {r['source_id'] for r in original['contracts']}
    assert len(contracts) == len({c['declaration'] for c in contracts}) == 120
    books = [check(path) for path in (
        'Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Definition_5_1.lean',
        'Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_1.lean',
        'Books/Analysis2_Tao_2022/Chap06/section04_part3.lean')]
    unchanged = []
    for path in ['ReasLib/Analysis/Calculus/Gradient.lean', 'lean-toolchain', 'lakefile.lean', 'lake-manifest.json']:
        baseline = subprocess.check_output(['git', 'show', f"{plan['target_baseline']}:{path}"], cwd=ROOT)
        assert baseline == (ROOT/path).read_bytes(), path
        unchanged.append({'path': path, 'sha256': sha(ROOT/path)})
    result = {
        'schema_version': 1, 'source_commit': plan['source_commit'],
        'implementation_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        'lean_version': version, 'manifest_sha256': sha(ROOT/'lake-manifest.json'),
        'core': core, 'core_scope': {'total_current_records': len(core), 'reused_exact_source_hashes': len(prior), 'recompiled_changed_modules_and_root': len(changed)},
        'certificate_checks': certificates, 'book_consumers': books,
        'source_mappings': source_mappings, 'contracts_and_axioms': contracts,
        'new_public_declarations_this_batch': 8, 'new_public_declarations_cumulative': 50,
        'existing_final_interfaces_used': 3, 'new_public_helpers': 0,
        'recovered_source_statements_this_batch': 15, 'recovered_source_statements_cumulative': 67,
        'smoke_examples': 23, 'axiom_audits': 120, 'unchanged_main_interfaces_and_build_settings': unchanged,
        'source_recovery_scope': 'All 67 source headers and section contexts recovered under target Lean 4.30; source Lean 4.13 types exported; independent cross-version semantic contract review remains pending.',
        'regression_scope': 'Current core source hashes and changed-module/root compiles; all Calculation certificates and 3 selected Books; not all Books or the rest of Optlib.',
        'local_only_no_push_without_explicit_user_authorization': True,
    }
    destination = LOGS/'calculation-completion-results.json'
    destination.write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
    print(f'PASS: {len(core)} current core/root records ({len(prior)} exact-hash reuses); 67 source recoveries; 23 examples; 120 axiom audits; 3 Books.')


if __name__ == '__main__':
    main()
