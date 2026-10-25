#!/usr/bin/env python3
"""Compile/export the frozen original Calculation with a prepared Lean 4.13 project.

Usage: python3 experiment/optlib-merge/tools/check_calculation_source.py /path/to/source-project
The isolated project must use the pinned mathematical dependencies in the source plan.
Does not fetch, change target dependencies, edit source statements, or promote ledger states.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

ROOT=Path(__file__).resolve().parents[3]
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source_project',type=Path)
    envroot=parser.parse_args().source_project.resolve()
    assert envroot!=ROOT
    assert subprocess.check_output(['git','branch','--show-current'],cwd=ROOT,text=True).strip()=='optlib-merge'
    plan=json.loads((ROOT/'experiment/optlib-merge/docs/batches/calculation-source-4.13-plan.json').read_text())
    source=envroot/'OptlibContract/Calculation.lean'
    snapshot=ROOT/'experiment/optlib-merge/docs/contracts/Calculation.source.lean.txt'
    assert sha(snapshot)==sha(source)==plan['source_sha256']
    version=subprocess.check_output(['lake','env','lean','--version'],cwd=envroot,text=True).strip()
    assert 'version 4.13.0' in version
    manifest=json.loads((envroot/'lake-manifest.json').read_text())
    actualpins={p['name']:p['rev'] for p in manifest['packages']}
    assert actualpins=={p['name']:p['rev'] for p in plan['mathematical_dependency_pins']}
    for name,rev in actualpins.items():
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=envroot/'.lake/packages'/name,text=True).strip()==rev
    rows=json.loads((ROOT/'experiment/optlib-merge/docs/calculation-plan.json').read_text())['entries']
    text='import OptlibContract.Calculation\nset_option pp.universes true\nset_option pp.explicit true\nset_option pp.fullNames true\n'
    for row in rows:text+=f"#check @{row['source_name']}\n#print axioms {row['source_name']}\n"
    probe=envroot/'Export.lean';probe.write_text(text)
    logs=ROOT/'experiment/optlib-merge/runtime/source-4.13';logs.mkdir(parents=True,exist_ok=True)
    (envroot/'.lake/build/lib/OptlibContract').mkdir(parents=True,exist_ok=True)
    checks=[]
    for cmd,name in [(['lake','env','lean','-o','.lake/build/lib/OptlibContract/Calculation.olean','OptlibContract/Calculation.lean'],'compile.log'),
                     (['lake','env','lean','Export.lean'],'export.log')]:
        p=logs/name;start=time.monotonic()
        with p.open('w') as f:code=subprocess.call(cmd,cwd=envroot,stdout=f,stderr=subprocess.STDOUT)
        print(name,code,flush=True)
        if code:raise RuntimeError(p.read_text()[-8000:])
        checks.append({'command':cmd,'exit_code':code,'log_sha256':sha(p),'seconds':round(time.monotonic()-start,3)})
    output=(logs/'export.log').read_text();contracts=[];position=0
    for row in rows:
        name=row['source_name'];match=re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]*)\]',output[position:])
        assert match,name
        axioms=[re.sub(r'\.\{[^}]*\}','',x.strip()) for x in match[1].split(',') if x.strip()]
        assert set(axioms)<={'propext','Classical.choice','Quot.sound'},(name,axioms)
        contracts.append({'source_id':row['source_id'],'name':name,'elaborated_type_display':output[position:position+match.start()].strip(),'axioms':axioms})
        position+=match.end()
    assert len(contracts)==67
    result={'source_commit':plan['source_commit'],'source_path':plan['source_path'],'source_sha256':sha(source),
        'lean_version':version,'mathematical_dependency_pins':plan['mathematical_dependency_pins'],
        'environment_note':plan['environment_note'],'checks':checks,'contracts':contracts,
        'scope':'Original Lean 4.13 compilation and full-type/axiom export for Calculation only; cross-version semantic review is separate.'}
    (ROOT/'experiment/optlib-merge/runtime/calculation-source-4.13-contracts.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('PASS: original Calculation and all 67 types/axiom exports.')

if __name__=='__main__':main()
