#!/usr/bin/env python3
"""Incremental serial validation of the scalar batch after a full core regression.

Reuses only matching source hashes from the preceding core regression, recompiles
the new scalar module and changed root, and reruns all additive/scalar consumers.
Does not accept/promote ledger entries or fetch dependencies.
"""
import json
import re
import subprocess
import sys

from check_calculation_add import ROOT, LOGS, sha, check

def main():
    assert subprocess.check_output(['git','branch','--show-current'],cwd=ROOT,text=True).strip()=='optlib-merge'
    scalar='ReasLib/Analysis/Calculus/Gradient/SMul.lean'
    previous=json.loads((LOGS/'core-results.json').read_text())
    expected={str(p.relative_to(ROOT)) for p in (ROOT/'ReasLib').rglob('*.lean')}- {scalar}
    prior=[r for r in previous if r['path'] not in (scalar,'ReasLib.lean')]
    assert {r['path'] for r in prior}==expected
    for r in prior:
        assert r['exit_code']==0 and r['sha256']==sha(ROOT/r['path']),r['path']
        assert '-DrelaxedAutoImplicit=false' in r['command']
    core=prior+[check(scalar,output=True),check('ReasLib.lean',output=True)]
    (LOGS/'core-results.json').write_text(json.dumps(core,indent=2)+'\n')
    subprocess.run([sys.executable,str(ROOT/'experiment/optlib-merge/tools/check_calculation_add.py'),
                    '--certificates-only'],cwd=ROOT,check=True)
    additive=json.loads((LOGS/'calculation-add-results.json').read_text())
    certs=[check('experiment/optlib-merge/tests/CalculationSMulRecovery.lean'),
           check('experiment/optlib-merge/tests/CalculationSMulSmoke.lean')]
    books=[check(path) for path in [
        'Books/FirstOrderMethodsOptimization_Beck_2017/Chap05/Definition_5_1.lean',
        'Books/FirstOrderMethodsOptimization_Beck_2017/Chap08/Algorithm_8_1.lean',
        'Books/Analysis2_Tao_2022/Chap06/section04_part3.lean']]
    plan=json.loads((ROOT/'experiment/optlib-merge/docs/batches/calculation-smul-plan.json').read_text())
    names=plan['public_declarations']+['OptlibRecovery.CalculationSMul.'+m['source_name'] for m in plan['mapping']]
    assert len(names)==len(set(names))==30
    text=(ROOT/'experiment/optlib-merge/tests/CalculationSMulRecovery.lean').read_text()
    text+='\nset_option pp.universes true\nset_option pp.explicit true\nset_option pp.fullNames true\n'
    for name in names: text+=f'#check @{name}\n#print axioms {name}\n'
    audit=LOGS/'smul-audit.lean';audit.write_text(text)
    certs.append(check(str(audit.relative_to(ROOT))))
    output=(ROOT/certs[-1]['log']).read_text()
    contracts=[];position=0
    for name in names:
        match=re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]*)\]',output[position:])
        assert match,name
        axioms=[re.sub(r'\.\{[^}]*\}','',x.strip()) for x in match[1].split(',') if x.strip()]
        assert set(axioms)<= {'propext','Classical.choice','Quot.sound'},(name,axioms)
        contracts.append({'declaration':name,'type_display':output[position:position+match.start()].strip(),'axioms':axioms})
        position+=match.end()
    result={'source_commit':plan['source_commit'],'main_commit':plan['main_commit'],
        'target_baseline':plan['target_baseline'],'lean_version':additive['lean_version'],
        'manifest_sha256':additive['manifest_sha256'],'core':core,'certificate_checks':certs,'book_consumers':books,
        'contracts_and_axioms':contracts,'source_recovery_scope':'20 source statements transported to target Lean 4.30; source 4.13 export and independent contract review tracked separately.',
        'smoke_examples':7,'public_declarations':10,'recovered_source_statements':20,
        'regression_scope':'All current ReasLib core source hashes, public entry, additive consumers and scalar/main mixed consumers; not all Books.'}
    (LOGS/'calculation-smul-results.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print(f'PASS: {len(core)} core/root records; 20 scalar recovery proofs, 7 smoke examples, 30 axiom audits.')

if __name__=='__main__': main()
