#!/usr/bin/env python3
"""Produce a lexical planning inventory; never a Lean acceptance certificate.

Usage: python3 experiment/optlib-merge/tools/scan_source.py /path/to/optlib
Output is written to experiment/optlib-merge/docs/source-inventory.json.
The scanner masks nested comments and strings, retaining offsets and newlines.
It does not elaborate types, qualify names, expand macros, or infer dependencies.
"""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess


def mask_noncode(text):
    out = list(text)
    i, depth, string = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                out[i:i + 2] = '  '
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                out[i:i + 2] = '  '
                depth -= 1
                i += 2
            else:
                if text[i] != '\n':
                    out[i] = ' '
                i += 1
        elif string:
            if text[i] == '\\' and i + 1 < len(text):
                out[i:i + 2] = [' ' if c != '\n' else '\n' for c in text[i:i + 2]]
                i += 2
            else:
                if text[i] == '"':
                    string = False
                if text[i] != '\n':
                    out[i] = ' '
                i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end < 0:
                end = len(text)
            out[i:end] = ' ' * (end - i)
            i = end
        elif text.startswith('/-', i):
            depth = 1
            out[i:i + 2] = '  '
            i += 2
        elif text[i] == '"':
            out[i] = ' '
            string = True
            i += 1
        else:
            i += 1
    if depth or string:
        raise ValueError('Unclosed comment/string: scanner requires manual review')
    return ''.join(out)


def git_rev(root):
    return subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    root = args.source.resolve()
    repo = Path(__file__).resolve().parents[3]
    if subprocess.check_output(['git', '-C', str(repo), 'branch', '--show-current'], text=True).strip() != 'optlib-merge':
        raise ValueError('Write operations are restricted to optlib-merge')
    destination = Path(__file__).resolve().parents[3] / 'experiment/optlib-merge/docs/source-inventory.json'
    commit = git_rev(root)
    # Record tracked source files only; root umbrella is included, lakefile is not.
    paths = subprocess.check_output(['git', '-C', str(root), 'ls-files', '*.lean'], text=True).splitlines()
    paths = [p for p in paths if p == 'Optlib.lean' or p.startswith('Optlib/')]
    decl_re = re.compile(
        r'^\s*(?:@\[[^\]\n]*\]\s*)*'
        r'(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public)\s+)*'
        r'(theorem|lemma|def|abbrev|class|structure|instance|inductive)\b([^\n]*)', re.M)
    files, totals = [], Counter()
    for relative in sorted(paths):
        raw = (root / relative).read_bytes()
        original = raw.decode('utf-8')
        code = mask_noncode(original)
        declarations = []
        for match in decl_re.finditer(code):
            kind, tail = match.groups()
            # This token may be unqualified, or an anonymous-instance type token.
            token_match = re.match(r'\s*([^\s(:{\[]+)', tail)
            name_token = token_match.group(1) if token_match else None
            line = code.count('\n', 0, match.start(1)) + 1
            declarations.append({
                'source_id': f'optsuite/optlib@{commit}:{relative}:{line}',
                'kind': kind, 'name_token': name_token, 'line': line,
                'source_line': original.splitlines()[line - 1].strip(),
                'elaborated_name': None, 'elaborated_type': None,
                'statement_dependencies': None, 'proof_dependencies': None,
                'decision': None, 'status': 'unreviewed',
            })
            totals[kind] += 1
        imports = re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)', code, re.M)
        modules = [m for group in imports for m in group.split()]
        tokens = Counter(re.findall(r'\b(?:sorry|sorryAx|admit|axiom)\b', code))
        files.append({
            'path': relative, 'module': relative[:-5].replace('/', '.'),
            'sha256': hashlib.sha256(raw).hexdigest(),
            'line_count': len(original.splitlines()), 'imports': modules,
            'optlib_imports': [m for m in modules if m == 'Optlib' or m.startswith('Optlib.')],
            'active_debt_token_scan': dict(sorted(tokens.items())),
            'declaration_candidates': declarations,
        })
    module_paths = {f['module']: f['path'] for f in files}
    graph = {f['path']: [module_paths[m] for m in f['optlib_imports'] if m in module_paths] for f in files}
    remaining, frontiers = set(graph), []
    while remaining:
        ready = sorted(p for p in remaining if not (set(graph[p]) & remaining))
        if not ready:
            raise ValueError(f'File import cycle: {sorted(remaining)}')
        frontiers.append(ready)
        remaining.difference_update(ready)
    source_manifest = json.loads((root / 'lake-manifest.json').read_text())
    mathlib = next(p['rev'] for p in source_manifest['packages'] if p['name'] == 'mathlib')
    result = {
        'schema_version': 1,
        'scope': 'lexical planning inventory, not an elaborated declaration inventory or verified dependency DAG',
        'source_repository': 'https://github.com/optsuite/optlib', 'source_commit': commit,
        'source_worktree_clean': not bool(subprocess.check_output(['git', '-C', str(root), 'status', '--porcelain'], text=True)),
        'source_toolchain': (root / 'lean-toolchain').read_text().strip(), 'source_mathlib_commit': mathlib,
        'source_files': len(files), 'source_lines': sum(f['line_count'] for f in files),
        'declaration_candidates': sum(totals.values()), 'candidate_kinds': dict(sorted(totals.items())),
        'lean_validation': 'not_run', 'semantic_review': 'not_run', 'accepted_units': 0,
        'limitations': [
            'Line anchors and name tokens are lexical, not Lean-qualified identities.',
            'Fields, constructors, generated declarations, macros and unusual syntax need Lean extraction.',
            'Section variables, implicit binders and instance arguments are not captured as full types.',
            'Import frontiers are file-level provenance only; they do not schedule declaration-level integration.',
            'No debt tokens is not proof of kernel correctness or absence of transitive axioms.',
        ],
        'file_import_frontiers': frontiers, 'files': files,
    }
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({k: result[k] for k in ['source_commit', 'source_files', 'source_lines', 'declaration_candidates', 'candidate_kinds', 'accepted_units']}, ensure_ascii=False))


if __name__ == '__main__':
    main()
