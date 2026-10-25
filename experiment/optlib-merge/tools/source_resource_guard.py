"""Bind named source-layer proof resources to their original accepted transaction.

These certificates are neither public library APIs nor Lean private constants.
The caller must supply the strictly validated owner Context, never an ad hoc commit.
"""
from pathlib import PurePosixPath
import hashlib
import json
import re
from owner_revisions import git_bytes


# Dedicated adapter for already compiled public modules. The frozen certificate
# parser is unchanged. Legal declaration modifiers close this header; malformed
# module continuations and imports after declarations remain errors.
def public_module_imports(text):
 out=[];i=0;depth=0;quoted=False;escape=False;clean=[]
 while i<len(text):
  a=text[i:i+2];c=text[i]
  if depth:
   if a=='/-':depth+=1;clean.extend('  ');i+=2;continue
   if a=='-/':depth-=1;clean.extend('  ');i+=2;continue
   clean.append('\n' if c=='\n' else ' ');i+=1;continue
  if quoted:
   clean.append('\n' if c=='\n' else ' ')
   if escape:escape=False
   elif c=='\\':escape=True
   elif c=='"':quoted=False
   i+=1;continue
  if c=='"':quoted=True;clean.append(' ');i+=1;continue
  if a=='/-':depth=1;clean.extend('  ');i+=2;continue
  if a=='--':
   while i<len(text) and text[i]!='\n':clean.append(' ');i+=1
   continue
  clean.append(c);i+=1
 if depth:raise ValueError('Unclosed Lean block comment')
 if quoted:raise ValueError('Unclosed Lean string')
 header=True
 for line in ''.join(clean).splitlines():
  line=line.strip()
  if not line:continue
  if line in ('module','prelude') and header:continue
  match=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(.+)',line)
  if match:
   if not header:raise ValueError('Import outside public module header')
   for mod in match[1].split():
    mod=mod.replace('«','').replace('»','')
    if not re.fullmatch(r'[\w.\-]+',mod):raise ValueError('Unparsed import token')
    out.append(mod)
  elif header:
   if not re.match(r'(?:(?:public|meta|unsafe|noncomputable|protected|private)\s+)*(?:open|noncomputable|namespace|set_option|universe|variable|section|def|theorem|lemma|structure|class|end|private|protected|abbrev|instance|example|attribute|syntax|macro|elab|export|opaque|initialize)\b|@\[|#',line):raise ValueError('Unparsed public module header: '+line)
   header=False
 return out



def is_source_layer_owner(root, owner):
    resolved = (root / owner).resolve()
    boundary = (root / 'experiment/optlib-merge/tests').resolve()
    return resolved == boundary or boundary in resolved.parents


def require_public_owner(root, owner, declaration):
    if is_source_layer_owner(root, owner) or declaration.startswith('OptlibRecovery.'):
        raise ValueError('Source-layer recovery cannot be counted as a public interface/definition')


def partition(expected, public_ids, resource_ids):
    if public_ids & resource_ids:
        raise ValueError('Source appears in both public and resource channels')
    if public_ids | resource_ids != expected:
        raise ValueError('Annotate all implemented theorem effects: public/resource coverage is not complete')


def _ref(root, ref):
    raw = (root / ref['path']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != ref['sha256']:
        raise ValueError('Source resource evidence changed: ' + ref['path'])
    return json.loads(raw)


def validate_resources(catalog, rows, units, root, context, implemented):
    annotations = catalog.get('source_resource_batches', [])
    if not annotations:
        return set(), []
    if context is None:
        raise ValueError('Source resources require a strictly validated transaction chain')
    covered, reports = set(), []
    required = {'source_id', 'kind', 'declaration', 'file', 'implementation_commit',
                'sha256', 'proof_source_manifest', 'full_type_axiom_audit',
                'source_contract_review', 'compile_record'}
    for batch in annotations:
        unit = units[batch['unit_id']]
        ids = batch['source_ids']
        resources = batch['resources']
        if any(not isinstance(r,dict) or set(r) != required for r in resources):
            raise ValueError('Incomplete source resource schema')
        if (not ids or len(ids) != len(set(ids)) or set(ids) != set(unit['source_ids'])
                or covered.intersection(ids)
                or len(resources) != len(ids)
                or {r['source_id'] for r in resources} != set(ids)
                or not batch.get('meaning', '').strip()):
            raise ValueError('Invalid, duplicate or incomplete source resource batch')
        linked = set()
        files = set()
        for resource in resources:
            if set(resource) != required or resource['kind'] != 'named_source_layer_certificate':
                raise ValueError('Unknown source resource schema/kind; Lean private constants are not supported')
            sid, name, path = resource['source_id'], resource['declaration'], resource['file']
            pp = PurePosixPath(path)
            if (str(pp) != path or pp.is_absolute() or '..' in pp.parts or '\\' in path
                    or not path.startswith('experiment/optlib-merge/tests/') or not path.endswith('.lean')
                    or not is_source_layer_owner(root,path)
                    or not name.startswith('OptlibRecovery.') or '_private' in name
                    or not re.fullmatch(r'[A-Za-z0-9_\u0080-\uffff.\u0027]+', name)):
                raise ValueError('Source resource owner/name is not a canonical named source-layer certificate')
            row = rows[sid]
            if (not implemented(row) or row['decision'] != 'keep_local'
                    or row['target']['files'] != [path] or row['target']['declarations'] != [name]
                    or row['target']['commit'] != resource['implementation_commit']
                    or row['target']['commit'] != unit['target']['commit']):
                raise ValueError('Source resource ledger/unit mapping or technical gates mismatch')
            anchors = [(rev, val) for rev, _, val in context.chain
                       if rev['implementation_commit'] == resource['implementation_commit']]
            if len(anchors) != 1:
                raise ValueError('Source resource has no unique original validated transaction')
            revision, validation = anchors[0]
            plan = _ref(root, revision['plan'])
            mapping = {m['source_id']: m for m in plan['mapping']}
            spec = next((u for u in plan['units'] if u['id'] == unit['id']), None)
            if (sid not in plan.get('source_resource_ids', []) or sid not in plan['selected_source_ids']
                    or spec is None or set(spec['source_ids']) != set(ids)
                    or mapping[sid].get('integration_channel') != 'source_resource'
                    or mapping[sid]['action'] != 'keep_local'
                    or mapping[sid]['source_kind'] not in ('theorem', 'lemma')
                    or mapping[sid]['recovery_declaration'] != name
                    or mapping[sid]['target'] != {'file': path, 'declaration': name}
                    or plan['recovery'] != path):
                raise ValueError('Source resource was not explicitly introduced by its original frozen plan')
            for key in ('statement_dependencies', 'proof_dependencies'):
                if unit[key] != spec[key]:
                    raise ValueError('Original source resource dependency classification changed')
            if row['status'] == 'merged' and (unit['status'] != 'accepted'
                    or any(row['verification'][g]['status'] != 'passed' for g in row['verification'])):
                raise ValueError('Unaccepted source resource cannot count as finally recovered')
            raw = (root / path).read_bytes()
            if (hashlib.sha256(raw).hexdigest() != resource['sha256']
                    or git_bytes(root, revision['implementation_commit'], path) != raw
                    or validation['current_lean_files'].get(path) != resource['sha256']):
                raise ValueError('Source resource owner differs from the original committed proof')
            if (resource['proof_source_manifest'] != validation['proof_source_manifest']
                    or resource['full_type_axiom_audit'] != validation['fresh_proof_audit']
                    or resource['source_contract_review'] != validation['source_contract_review']):
                raise ValueError('Source resource evidence was relabelled with another context')
            manifest = _ref(root, resource['proof_source_manifest'])
            audit = _ref(root, resource['full_type_axiom_audit'])
            review = _ref(root, resource['source_contract_review'])
            record = resource['compile_record']
            if (manifest['plan'] != revision['plan']
                    or manifest['new_current_lean_files'].get(path) != resource['sha256']
                    or audit['proof_source_manifest'] != resource['proof_source_manifest']
                    or review['verdict'] != 'approved' or sid not in review['source_ids']
                    or review['implementation_commit'] != revision['implementation_commit']
                    or review['frozen_plan'] != revision['plan']
                    or review['recovery'] != {'path': path, 'sha256': resource['sha256']}
                    or record not in validation['certificate_checks']
                    or record not in validation['checked_records']
                    or record['path'] != path or record['sha256'] != resource['sha256']
                    or record['exit_code'] != 0 or record['kind'] != 'source_certificate'
                    or record.get('proof_source_manifest_sha256') != resource['proof_source_manifest']['sha256']):
                raise ValueError('Source resource lacks original manifested recovery compile and exact source approval')
            if hashlib.sha256((root / record['log']).read_bytes()).hexdigest() != record['log_sha256']:
                raise ValueError('Source resource recovery compile log changed')
            matches = [c for c in audit['contracts_and_axioms'] if c['declaration'] == name]
            if (len(matches) != 1 or not matches[0]['type_display'].strip()
                    or '⋯' in matches[0]['type_display']
                    or not set(matches[0]['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}):
                raise ValueError('Source resource lacks complete safe original type/axiom audit')
            linked.add(name)
            files.add(path)
        if (linked != set(unit['target']['declarations'])
                or files != set(unit['target']['files'])):
            raise ValueError('Source resource unit has unlinked owners or declarations')
        covered.update(ids)
        reports.append({'unit_id': unit['id'], 'source_ids': list(ids),
                        'meaning': batch['meaning'], 'resources': resources,
                        'source_theorems': len(ids),
                        'named_source_certificate_count': len(linked),
                        'kernel_private_count': 0})
    # Source-only recovery certificates must never be dependencies of public core.
    for path in [root / 'ReasLib.lean', *(root / 'ReasLib').rglob('*.lean')]:
        if any(m.startswith('experiment.optlib-merge.tests.') for m in public_module_imports(path.read_text())):
            raise ValueError('Public core imports source recovery tests')
    return covered, reports
