"""Synthetic guard unit tests. Fixtures are not Lean or source-acceptance evidence.

Actual new-source compilation and strictly validated-chain integration remain
separate mandatory checks after the candidate is independently reviewed.
"""
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import hashlib,json,sys,tempfile,unittest
sys.path.insert(0,str(Path(__file__).resolve().parent))
import source_resource_guard as guard
import merge_statistics as stats

class Fixture:
    def __init__(self,root):
        self.root=root;self.commit='a'*40;self.sid='TEST-RESOURCE';self.name='OptlibRecovery.helper'
        self.path='experiment/optlib-merge/tests/Resource.lean';self.prefix='experiment/optlib-merge/runtime/fixture/'
        (root/'ReasLib').mkdir();(root/'ReasLib.lean').write_text('\n')
        self.original=b'namespace OptlibRecovery\ntheorem helper : True := True.intro\nend OptlibRecovery\n'
        self.put(self.path,self.original);self.h=hashlib.sha256(self.original).hexdigest()
        self.spec={'id':'SOURCE-RESOURCES','source_ids':[self.sid],'statement_dependencies':[],'proof_dependencies':[]}
        self.plan={'mapping':[{'source_id':self.sid,'source_kind':'lemma','recovery_declaration':self.name,'action':'keep_local','integration_channel':'source_resource','target':{'file':self.path,'declaration':self.name}}],
            'units':[self.spec],'selected_source_ids':[self.sid],'source_resource_ids':[self.sid],'recovery':self.path}
        self.plan_ref=self.js('experiment/optlib-merge/docs/plan.json',self.plan)
        self.manifest={'plan':self.plan_ref,'new_current_lean_files':{self.path:self.h}}
        self.manifest_ref=self.js(self.prefix+'manifest.json',self.manifest)
        self.log=self.prefix+'recovery.log';self.put(self.log,b'Synthetic unit-test fixture only; no actual Lean run.\n')
        self.record={'path':self.path,'sha256':self.h,'exit_code':0,'kind':'source_certificate','log':self.log,
            'log_sha256':hashlib.sha256((root/self.log).read_bytes()).hexdigest(),'proof_source_manifest_sha256':self.manifest_ref['sha256']}
        self.audit={'proof_source_manifest':self.manifest_ref,'contracts_and_axioms':[{'declaration':self.name,'type_display':'@OptlibRecovery.helper : True','axioms':[]}]}
        self.audit_ref=self.js(self.prefix+'audit.json',self.audit)
        self.review={'verdict':'approved','source_ids':[self.sid],'implementation_commit':self.commit,'frozen_plan':self.plan_ref,'recovery':{'path':self.path,'sha256':self.h}}
        self.review_ref=self.js(self.prefix+'review.json',self.review)
        self.val={'proof_source_manifest':self.manifest_ref,'fresh_proof_audit':self.audit_ref,'source_contract_review':self.review_ref,
            'current_lean_files':{self.path:self.h},'certificate_checks':[self.record],'checked_records':[self.record]}
        self.rev={'implementation_commit':self.commit,'plan':self.plan_ref}
        self.context=SimpleNamespace(chain=[(self.rev,{},self.val)])
        self.row={'id':self.sid,'source':{'kind':'lemma'},'decision':'keep_local','status':'merged',
            'verification':{g:{'status':'passed','evidence':['synthetic']} for g in ('proof','source_recovery','regression','axiom_audit','source_contract')},
            'target':{'files':[self.path],'declarations':[self.name],'commit':self.commit}}
        self.unit={**self.spec,'status':'accepted','target':self.row['target']}
        self.resource={'source_id':self.sid,'kind':'named_source_layer_certificate','declaration':self.name,'file':self.path,'implementation_commit':self.commit,'sha256':self.h,
            'proof_source_manifest':self.manifest_ref,'full_type_axiom_audit':self.audit_ref,'source_contract_review':self.review_ref,'compile_record':self.record}
        self.catalog={'source_resource_batches':[{'unit_id':self.unit['id'],'source_ids':[self.sid],'resources':[self.resource],'meaning':'Synthetic fixture, not accepted mathematical evidence.'}]}
    def put(self,path,data):
        f=self.root/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(data)
    def js(self,path,obj):
        self.put(path,(json.dumps(obj,sort_keys=True)+'\n').encode());return {'path':path,'sha256':hashlib.sha256((self.root/path).read_bytes()).hexdigest()}
    def check(self):
        with patch.object(guard,'git_bytes',lambda root,commit,path:self.original if commit==self.commit and path==self.path else None):
            return guard.validate_resources(self.catalog,{self.sid:self.row},{self.unit['id']:self.unit},self.root,self.context,stats.implemented)

class ResourceTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.f=Fixture(Path(self.tmp.name))
    def tearDown(self):self.tmp.cleanup()
    def test_public_module_headers(self):
        header='/- outer /- nested -/ comment -/\nmodule\npublic import Mathlib.Data.Real.Basic ReasLib.Other\n'
        for command in ['public theorem T : True := True.intro', 'public section',
                'public noncomputable section', 'unsafe def f := 1', '@[simp] public lemma T : True := True.intro']:
            self.assertEqual(guard.public_module_imports(header+command),['Mathlib.Data.Real.Basic','ReasLib.Other'])
        for bad in ['module\nimport Mathlib.\n Data.Real.Basic', 'public theorem T : True := True.intro\nimport ReasLib.Other', '/- unclosed']:
            with self.assertRaises(ValueError):guard.public_module_imports(bad)
    def test_public_module_strings_and_comments(self):
        source='module\npublic import ReasLib.Other /- nested /- inner -/ comment -/\npublic def value := "a\nimport Fake.Module\n"\n-- import Fake.Other\n'
        self.assertEqual(guard.public_module_imports(source),['ReasLib.Other'])
        with self.assertRaises(ValueError):guard.public_module_imports('public import "unterminated')
    def test_public_declaration_resource_scan(self):
        self.f.put('ReasLib/Public.lean',b'module\npublic import Mathlib.Data.Real.Basic\npublic theorem T : True := True.intro\n')
        self.f.check()
        self.f.put('ReasLib/Public.lean',b'module\npublic import \xc2\xabexperiment\xc2\xbb.\xc2\xaboptlib-merge\xc2\xbb.tests.Resource\npublic theorem T : True := True.intro\n')
        with self.assertRaisesRegex(ValueError,'Public core imports'):self.f.check()
    def test_named_resource(self):
        ids,reports=self.f.check();self.assertEqual(ids,{self.f.sid});self.assertEqual(reports[0]['kernel_private_count'],0)
    def test_empty_legacy_catalog(self):self.assertEqual(guard.validate_resources({}, {}, {}, self.f.root,None,stats.implemented),(set(),[]))
    def test_partition(self):
        guard.partition({'A','B'},{'A'},{'B'})
        for a,b in [({'A'},{'A','B'}),({'A'},set()),({'A','C'},{'B'})]:
            with self.assertRaises(ValueError):guard.partition({'A','B'},a,b)
    def test_public_metrics_unchanged_by_resource(self):
        rows=[{'id':x,'target':{'declarations':['X']}} for x in ('A','B')]
        m=stats.metrics(rows,{'X':{'origin':'existing_public','role':'source_interface'}})
        # Resource rows do not enter metrics, denominator, groups or helper cost.
        before=deepcopy(m);guard.partition({'A','B','R'},{'A','B'},{'R'})
        self.assertEqual(m,before);self.assertEqual(m['interface_reduction_percent'],50)
    def mixed_build(self,catalog,ledger,unit_plan):
        path=self.f.root/'catalog.json';path.write_text(json.dumps(catalog))
        with patch.object(stats,'CATALOG',path), patch.object(stats,'validated_revision',lambda _:self.f.context), \
                patch.object(stats,'check_current',lambda *_:None), \
                patch.object(guard,'git_bytes',lambda root,commit,path:self.f.original if commit==self.f.commit and path==self.f.path else None):
            return stats.build(ledger,unit_plan,self.f.root)
    def mixed_fixture(self):
        self.f.put('ReasLib/Public.lean',b'theorem Shared : True := True.intro\n')
        target={'files':['ReasLib/Public.lean'],'declarations':['Shared'],'commit':'b'*40}
        public=[]
        for sid in ('A','B'):
            row=deepcopy(self.f.row);row.update(id=sid,decision='reuse_existing',target=deepcopy(target));public.append(row)
        unit={'id':'PUBLIC','title':'PUBLIC','source_ids':['A','B'],'status':'accepted','target':target}
        self.f.unit['title']='RESOURCES'
        catalog={**deepcopy(self.f.catalog),'source_commit':'c'*40,'complete_new_owner_modules':[],
            'batches':[{'unit_id':'PUBLIC','source_ids':['A','B'],'targets':[{'declaration':'Shared','file':'ReasLib/Public.lean','origin':'existing_public','role':'source_interface'}],
                'consolidation_kind':'canonical_composition','group_notes':{'A+B':'Synthetic shared public interface'},'meaning':'Synthetic only','preservation':'Synthetic only'}],
            'cross_batch_group_notes':{}}
        ledger={'source_commit':'c'*40,'entries':public+[self.f.row]}
        unit_plan={'units':[unit,self.f.unit]}
        return catalog,ledger,unit_plan
    def test_synthetic_mixed_stats_build(self):
        # Complete build(), but synthetic contexts: NOT real-chain acceptance evidence.
        cat,ledger,units=self.mixed_fixture();after=self.mixed_build(cat,ledger,units)
        self.assertEqual(after['implementation']['source_theorems'],3)
        self.assertEqual(after['implementation']['public_mapped_source_theorems'],2)
        self.assertEqual(after['implementation']['source_resource_theorems'],1)
        self.assertEqual(after['implementation']['distinct_public_source_interfaces'],1)
        self.assertEqual(after['implementation']['interface_reduction_percent'],50)
        self.assertEqual(after['final_acceptance']['source_theorems'],3)
        oldcat=deepcopy(cat);oldcat.pop('source_resource_batches')
        before=self.mixed_build(oldcat,{'source_commit':'c'*40,'entries':ledger['entries'][:2]}, {'units':units['units'][:1]})
        public_metrics=deepcopy(after['implementation'])
        for key in ['public_mapped_source_theorems','source_resource_theorems','named_source_certificate_count','kernel_private_count','interface_reduction_denominator']:public_metrics.pop(key)
        public_metrics['source_theorems']=2
        self.assertEqual(public_metrics,before['implementation'])
    def test_stats_build_public_alias_rejected(self):
        for owner in ['experiment/optlib-merge/./tests/Resource.lean',str(self.f.root/self.f.path)]:
            cat,ledger,units=self.mixed_fixture()
            cat['batches'][0]['targets'][0]['file']=owner
            for row in ledger['entries'][:2]:row['target']['files']=[owner]
            units['units'][0]['target']['files']=[owner]
            with self.assertRaisesRegex(ValueError,'Source-layer recovery'):self.mixed_build(cat,ledger,units)
    def test_stats_build_public_definition_rejected(self):
        cat,ledger,units=self.mixed_fixture();row=deepcopy(self.f.row);row.update(id='DEF',source={'kind':'def'})
        unit={'id':'DATA','title':'DATA','source_ids':['DEF'],'status':'accepted','target':row['target']}
        ledger['entries'].append(row);units['units'].append(unit)
        cat['data_batches']=[{'unit_id':'DATA','source_ids':['DEF'],'meaning':'Synthetic only','targets':[{'declaration':self.f.name,'file':self.f.path,'origin':'new_public','role':'public_definition'}]}]
        with self.assertRaisesRegex(ValueError,'Source-layer recovery'):self.mixed_build(cat,ledger,units)
    def test_requires_context(self):
        self.f.context=None
        with self.assertRaises(ValueError):self.f.check()
    def test_reject_categories_owners_names(self):
        for key,value in [('kind','lean_private'),('kind','new_public'),('file','ReasLib/Fake.lean'),('file','experiment/optlib-merge/tests/../Fake.lean'),('declaration','_private.Fake.0.helper'),('declaration','helper')]:
            old=self.f.resource[key];self.f.resource[key]=value
            with self.assertRaises(ValueError):self.f.check()
            self.f.resource[key]=old
    def test_public_owner_aliases_and_namespace(self):
        for owner in ['experiment/optlib-merge/tests/Resource.lean',
                'experiment/optlib-merge/./tests/Resource.lean',str(self.f.root/self.f.path)]:
            with self.assertRaises(ValueError):guard.require_public_owner(self.f.root,owner,'Some.theorem')
        with self.assertRaises(ValueError):guard.require_public_owner(self.f.root,'ReasLib/Good.lean','OptlibRecovery.fake')
        guard.require_public_owner(self.f.root,'ReasLib/Good.lean','Good.theorem')
    def test_bound_artifact_hashes(self):
        for ref in [self.f.manifest_ref,self.f.audit_ref,self.f.review_ref]:
            path=self.f.root/ref['path'];before=path.read_bytes();path.write_bytes(before+b' ')
            with self.assertRaises(ValueError):self.f.check()
            path.write_bytes(before)
    def test_original_channel_action_and_recovery_mapping(self):
        for key,value in [('integration_channel','public'),('action','reuse_existing'),('recovery_declaration','OptlibRecovery.other')]:
            old=self.f.plan['mapping'][0][key];self.f.plan['mapping'][0][key]=value
            self.f.rev['plan']=self.f.js(self.f.plan_ref['path'],self.f.plan)
            with self.assertRaises(ValueError):self.f.check()
            self.f.plan['mapping'][0][key]=old
    def test_wrong_compilation_command(self):
        bad=deepcopy(self.f.record);bad['command']=['false'];self.f.resource['compile_record']=bad
        with self.assertRaises(ValueError):self.f.check()
    def test_wrong_commit_mapping_or_hash(self):
        for key,value in [('implementation_commit','b'*40),('declaration','OptlibRecovery.other'),('sha256','0'*64)]:
            old=self.f.resource[key];self.f.resource[key]=value
            with self.assertRaises(ValueError):self.f.check()
            self.f.resource[key]=old
    def test_no_retroactive_reclassification(self):
        self.f.plan['source_resource_ids']=[];self.f.rev['plan']=self.f.js(self.f.plan_ref['path'],self.f.plan)
        with self.assertRaises(ValueError):self.f.check()
    def test_original_dependency_edges(self):
        self.f.unit['proof_dependencies']=['invented']
        with self.assertRaises(ValueError):self.f.check()
    def test_old_manifest_relabel_rejected(self):
        self.f.resource['proof_source_manifest']={'path':self.f.prefix+'later-manifest.json','sha256':'0'*64}
        with self.assertRaises(ValueError):self.f.check()
    def test_later_chain_retains_original_manifest(self):
        self.f.context.chain.append(({'implementation_commit':'b'*40},{},{'proof_source_manifest':{'path':'unrelated','sha256':'f'*64}}))
        self.assertEqual(self.f.check()[0],{self.f.sid})
    def test_actual_log_and_owner_bytes(self):
        self.f.put(self.f.log,b'changed')
        with self.assertRaises(ValueError):self.f.check()
        self.f.put(self.f.log,b'Synthetic unit-test fixture only; no actual Lean run.\n')
        self.f.put(self.f.path,b'changed')
        with self.assertRaises(ValueError):self.f.check()
    def test_missing_or_unsafe_audit(self):
        for records in [[],[{'declaration':self.f.name,'type_display':'... ⋯','axioms':[]}],[{'declaration':self.f.name,'type_display':'True','axioms':['sorryAx']}]]:
            old=self.f.audit['contracts_and_axioms'];self.f.audit['contracts_and_axioms']=records
            r=self.f.js(self.f.audit_ref['path'],self.f.audit);self.f.val['fresh_proof_audit']=r;self.f.resource['full_type_axiom_audit']=r
            with self.assertRaises(ValueError):self.f.check()
            self.f.audit['contracts_and_axioms']=old
    def test_absent_record_or_nonzero_exit(self):
        self.f.val['certificate_checks']=[]
        with self.assertRaises(ValueError):self.f.check()
        self.f.val['certificate_checks']=[self.f.record];self.f.record['exit_code']=1
        with self.assertRaises(ValueError):self.f.check()
    def test_technical_and_final_gates(self):
        for gate in ['proof','source_contract']:
            self.f.row['verification'][gate]['status']='pending'
            with self.assertRaises(ValueError):self.f.check()
            self.f.row['verification'][gate]['status']='passed'
    def test_duplicate_and_incomplete_resource(self):
        self.f.catalog['source_resource_batches'][0]['resources'].append(deepcopy(self.f.resource))
        with self.assertRaises(ValueError):self.f.check()
        self.f.catalog['source_resource_batches'][0]['resources'].pop();self.f.resource.pop('compile_record')
        with self.assertRaises(ValueError):self.f.check()
    def test_public_core_import_rejected(self):
        (self.f.root/'ReasLib.lean').write_text('import «experiment».«optlib-merge».tests.Resource\n')
        with self.assertRaises(ValueError):self.f.check()

if __name__=='__main__':unittest.main(verbosity=2)
