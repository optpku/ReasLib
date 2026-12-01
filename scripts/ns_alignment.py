"""Rank NS integration candidates against the pre-pilot ReasLib theorem inventory."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import math
import os
import re
from pathlib import Path
import subprocess
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]
BASE = "01fcd8aa0b4594cdeae9bb93bf6f9acb2e19a711"


def run_lean(mode, input_file, output_file):
    subprocess.run(["lean", "--run", str(ROOT / "scripts/ns_alignment.lean"), mode, input_file, output_file],
                   cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"), check=True)


def extract(pool, plan, out, workers, base):
    host = subprocess.check_output(["git", "-C", ROOT, "ls-tree", "-r", "--name-only", base,
                                    "--", "ReasLib"], text=True).splitlines()
    modified = subprocess.check_output(
        ["git", "-C", ROOT, "diff", "--no-renames", "--name-only", "--diff-filter=MD",
         base, "--", "ReasLib"], text=True).splitlines()
    if any(name.endswith(".lean") for name in modified):
        raise ValueError("compile the selected native baseline before indexing modified modules")
    rows = []
    paths = {}
    for side, names, artifacts in (
            ("ns", sorted(plan["modules"]), pool / ".lake/namespaced/openai/.lake/build/lib/lean"),
            ("host", [".".join(Path(p).with_suffix("").parts) for p in host if p.endswith(".lean")],
             ROOT / ".lake/build/lib/lean")):
        for name in names:
            path = artifacts / Path(*name.split(".")).with_suffix(".olean")
            paths[name] = str(path)
            rows.append((side, name, path))
    chunks = [rows[i:i+160] for i in range(0, len(rows), 160)]
    def scan(pair):
        i, chunk = pair
        inp = out / f"chunk-{i:03d}.tsv"
        inp.write_text("".join(f"{n}\t{p}\n" for _, n, p in chunk))
        run_lean("scan", inp, out / f"types-{i:03d}.tsv")
    with ThreadPoolExecutor(max_workers=workers) as executor:
        list(executor.map(scan, enumerate(chunks)))
    (out / "paths.json").write_text(json.dumps(paths))
    (out / "baseline.json").write_text(json.dumps({"host_tree": base,
        "target_head": subprocess.check_output(["git","-C",ROOT,"rev-parse","HEAD"],text=True).strip(),
        "lean_toolchain": (ROOT/"lean-toolchain").read_text().strip(),
        "mathlib": next(p["rev"] for p in json.loads((ROOT/"lake-manifest.json").read_text())["packages"]
                        if p["name"]=="mathlib")}, indent=2)+"\n")
    print(f"Read {len(rows)} compiled modules", flush=True)


def reference_sites(pool, plan, anchors):
    """Find elaborated references to the selected declarations, including local proof steps."""
    artifacts = pool / ".lake/namespaced/openai/.lake/build/lib/lean"
    matches = []
    for module in sorted(plan["modules"]):
        path = artifacts.joinpath(*module.split(".")).with_suffix(".ilean")
        data = json.loads(path.read_bytes())
        if data["module"] != module or data["version"] != 5:
            raise ValueError(f"unexpected Lean reference index in {path}")
        for key, entry in data["references"].items():
            constant = json.loads(key).get("c", {})
            name = constant.get("n")
            if name not in anchors:
                continue
            for row in entry.get("usages", []):
                matches.append(dict(anchor=name, provider=constant["m"], module=module,
                                    declaration=row[4] if len(row) > 4 else None, line=row[0] + 1))
    return dict(modules_scanned=len(plan["modules"]), anchors=sorted(anchors), references=matches)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["extract","rank","uses"])
    p.add_argument("--pool", type=Path, default=ROOT.parent / "ReasPool")
    p.add_argument("--plan", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--base", default=BASE)
    p.add_argument("--anchor", action="append", help="exact Lean declaration to trace (repeatable)")
    args = p.parse_args()
    if bool(args.anchor) != (args.action == "uses"):
        p.error("uses requires one or more --anchor arguments")
    plan = json.loads(args.plan.read_text())
    out = args.out.resolve()
    if args.action == "extract":
        out.mkdir(parents=True, exist_ok=False)
        extract(args.pool.resolve(), plan, out, min(32, int(os.environ.get("SLURM_CPUS_PER_TASK","1"))), args.base)
    elif args.action == "uses":
        out.mkdir(parents=True, exist_ok=False)
        report = reference_sites(args.pool.resolve(), plan, set(args.anchor))
        (out / "references.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
        print(f"Found {len(report['references'])} references in {report['modules_scanned']} modules")
    else:
        rank(plan, out, args.pool.resolve())


def tokens(name):
    pieces = re.findall(r"[A-Z]+(?=[A-Z][a-z]|$)|[A-Z]?[a-z]+|[0-9]+", name)
    return [p.lower() for p in pieces if len(p) > 2 and p.lower() not in
            {"theorem", "inst", "left", "right", "self", "this", "that", "aux", "the", "and"}]


def profiles(out):
    rows = defaultdict(list)
    for f in sorted(out.glob("types-*.tsv")):
        with f.open() as stream:
            for line in stream:
                kind, mod, *fields = line.rstrip("\n").split("\t")
                if kind == "M":
                    rows[mod] = []
                else:
                    name, fp, refs = fields
                    rows[mod].append((name, fp, refs))
    return rows


def features(rows):
    symbols, words = Counter(), Counter()
    for name, _, refs in rows:
        words.update(set(tokens(name.split(".")[-1])))
        symbols.update({n for n in refs.split() if not any(
            p.startswith(("inst", "to")) and len(p) > 2 and (p.startswith("inst") or p[2].isupper())
            for p in n.split("."))})
    return symbols, words


def matrix(documents, vocab, idf):
    import numpy as np
    from scipy.sparse import csr_matrix
    values, columns, offsets = [], [], [0]
    for doc in documents:
        items = [(vocab[w], math.log1p(c)*idf[w]) for w, c in doc.items() if w in vocab]
        norm = math.sqrt(sum(v*v for _, v in items)) or 1
        for col, val in items:
            columns.append(col)
            values.append(val/norm)
        offsets.append(len(columns))
    return csr_matrix((np.asarray(values, dtype=np.float32), columns, offsets),
                      shape=(len(offsets) - 1, len(vocab)))


def host_matrices(targets, spaces):
    return [matrix((d[field] for d in targets), vocab, idf).T
            for field, (vocab, idf) in enumerate(spaces)]


def similarities(matrices, queries, spaces):
    for field, (vocab, idf) in enumerate(spaces):
        query = matrix((d[field] for d in queries), vocab, idf)
        yield (query @ matrices[field]).toarray()


def calibrate(host, rows, host_docs, spaces):
    import numpy as np
    eligible = [i for i,n in enumerate(host) if len(rows[n]) >= 4]
    eligible.sort(key=lambda i: sha256(host[i].encode()).digest())
    sample = eligible[:800]
    if len(sample) < 4:
        raise ValueError("insufficient native host controls")
    training = list(host_docs)
    queries = []
    for i in sample:
        # No held-out theorem contributes to the candidate profile of its module.
        thms = sorted(rows[host[i]], key=lambda r: sha256(r[0].encode()).digest())
        training[i] = features(thms[::2])
        queries.append(features(thms[1::2]))
    weights = (0., .25, .5, .75, 1.)
    counts = {w: [[0,0],[0,0]] for w in weights}
    competing = {w: [] for w in weights}
    half = len(sample)//2
    matrices = host_matrices(training, spaces)
    for begin in range(0,len(sample),100):
        a,b = similarities(matrices, queries[begin:begin+100], spaces)
        for w in weights:
            score = w*a+(1-w)*b
            for j,(i, scores) in enumerate(zip(sample[begin:begin+100],score)):
                # Ties count against the retrieval method.
                pos = np.count_nonzero(scores >= scores[i])
                cc = counts[w][int(begin+j >= half)]
                cc[0] += int(pos == 1)
                cc[1] += int(pos <= 5)
                if begin+j < half:
                    competing[w].append(float(max(scores[:i].max(initial=0), scores[i+1:].max(initial=0))))
    best = max(weights,key=lambda w:(counts[w][0][1], counts[w][0][0],-abs(w-.5)))
    return best, dict(tune=half, test=len(sample)-half, hit_counts=counts,
                      other_file_p90=float(np.quantile(competing[best],.9)))


def exact_pairs(rows, ns, host, out):
    paths = json.loads((out/"paths.json").read_text())
    native, origins = defaultdict(list), defaultdict(list)
    for mods, index in ((host,native),(ns,origins)):
        for mod in mods:
            for name,fp,_ in rows[mod]:
                index[fp].append((mod,name))
    proposals = []
    for fp, group in origins.items():
        group.sort()
        for pos,(m,n) in enumerate(group):
            if native[fp]:
                # One representative per matching fingerprint suffices for triage.
                h,a = min(native[fp])
                proposals.append(("host",m,n,h,a))
            if pos:
                h,a = group[0]
                proposals.append(("incoming",m,n,h,a))
    inp, chk = out/"exact-input.tsv", out/"exact-results.tsv"
    inp.write_text("".join(f"{paths[m]}\t{n}\t{paths[h]}\t{a}\n" for _,m,n,h,a in proposals))
    run_lean("check",inp,chk)
    checks = chk.read_text().splitlines()
    if len(checks)!=len(proposals):
        raise ValueError("incomplete exact check")
    confirmed = []
    for proposal, line in zip(proposals, checks):
        left,right,equal=line.split("\t")
        if (left,right)!=(proposal[2],proposal[4]):
            raise ValueError("exact check order changed")
        if equal=="true":
            confirmed.append(proposal)
    return confirmed, len(proposals)


def native_proof_savings(module, matches, paths, plan, pool):
    """Estimate removed tactic lines when a native constant replaces the proof body."""
    pairs = [m for m in matches if m["placement"] == "use_native_theorem"]
    if not pairs:
        return 0
    source = pool.joinpath(*module.split(".")).with_suffix(".lean").read_bytes()
    if sha256(source).hexdigest() != plan["modules"][module]["sha256"]:
        raise ValueError(f"source no longer matches the plan: {module}")
    lines = source.decode().splitlines()
    locations = json.loads(Path(paths[module]).with_suffix(".ilean").read_text())["decls"]
    for match in pairs:
        location = locations.get(match["source"])
        if location is None:
            continue
        first, _, last, *_ = location
        for i in range(first, last + 1):
            if re.search(r":=\s*(?:by)?\s*$", lines[i]):
                # The new proof term occupies one line after the signature.
                match["estimated_proof_lines_saved"] = max(0, last - i - 1)
                break
    return sum(m.get("estimated_proof_lines_saved", 0) for m in pairs)


def rank(plan, out, pool):
    import networkx as nx
    import numpy as np
    rows = profiles(out)
    paths = json.loads((out/"paths.json").read_text())
    if rows.keys() != paths.keys():
        raise ValueError("incomplete module index; finish extraction before ranking")
    ns = sorted(plan["modules"])
    host = sorted(k for k in rows if k not in plan["modules"])
    host_docs = [features(rows[n]) for n in host]
    spaces = []
    for field in (0,1):
        freq = Counter()
        for doc in host_docs:
            freq.update(doc[field].keys())
        idf = {w: math.log((1+len(host))/(1+c)) for w,c in freq.items() if c <= .20*len(host)}
        spaces.append(({w:i for i,w in enumerate(idf)}, idf))
    weight, calibration = calibrate(host,rows,host_docs,spaces)
    print("Retrieval calibrated",calibration,flush=True)
    pairs, checks = exact_pairs(rows,ns,host,out)
    matches = defaultdict(list)
    for kind,m,n,h,a in pairs:
        matches[m].append(dict(kind=kind,source=n,target=a,module=h))
    # Retain direction in the DAG for dependency costs and real consumers.
    dag = nx.DiGraph()
    dag.add_nodes_from(ns)
    for n,data in plan["modules"].items():
        dag.add_edges_from((dep,n) for dep in data["dependencies"])
    for module, candidates in matches.items():
        for pair in candidates:
            provider = pair["module"]
            if pair["source"] == pair["target"]:
                pair["placement"] = "audit_same_name"
            elif pair["kind"] == "host":
                pair["placement"] = "use_native_theorem"
            elif provider == module:
                pair["placement"] = "same_module"
            elif nx.has_path(dag, provider, module):
                pair["placement"] = "provider_is_upstream"
            elif nx.has_path(dag, module, provider):
                pair["placement"] = "source_is_upstream"
            else:
                pair["placement"] = "review_shared_dependency"
    graph = dag.to_undirected()
    communities = sorted(nx.community.louvain_communities(graph,seed=435),key=lambda g:min(g))
    membership = {n:i for i,g in enumerate(communities) for n in g}
    baseline = defaultdict(set)
    for n in ns:
        part=n.partition(".NavierStokes.")
        topic=part[2].split(".")[0] if part[1] else "Support"
        baseline[topic].add(n)
    installed = {n for n, info in plan["modules"].items()
                 if ROOT.joinpath(*info["target"].split(".")).with_suffix(".lean").is_file()}
    matrices = host_matrices(host_docs, spaces)
    records=[]
    for start in range(0,len(ns),100):
        batch=ns[start:start+100]
        a,b=similarities(matrices,[features(rows[n]) for n in batch],spaces)
        for n,scores in zip(batch,weight*a+(1-weight)*b):
            indices=np.argsort(-scores,kind="stable")[:3]
            deps=nx.ancestors(dag,n)|{n}
            records.append(dict(module=n,community=membership[n],theorems=len(rows[n]),
                direct_clients=dag.out_degree(n),outside_clients=sum(membership[x]!=membership[n] for x in dag.successors(n)),
                clients=len(nx.descendants(dag,n)),new_closure=len(deps-installed),installed=n in installed,
                similar=[(host[i],round(float(scores[i]),4)) for i in indices if scores[i]>0],
                exact=matches[n]))
    groups=[]
    for i,group in enumerate(communities):
        linked=sorted((r for r in records if r["community"]==i),key=lambda r:(-r["direct_clients"],r["module"]))
        groups.append(dict(id=i,modules=len(group),hubs=[r["module"] for r in linked[:3]]))
    queue=defaultdict(list)
    for r in records:
        reuse = [m for m in r["exact"] if m["placement"] != "audit_same_name"]
        r["estimated_native_proof_lines_saved"] = native_proof_savings(
            r["module"], reuse, paths, plan, pool)
        if any(m["kind"] == "host" for m in reuse):
            route = "compare_host_theorems"
        elif any(m["kind"] == "incoming" for m in reuse):
            route = "compare_incoming_theorems"
        elif r["similar"] and r["similar"][0][1] >= calibration["other_file_p90"]:
            route = "inspect_host_topic"
        elif not r["theorems"]:
            route = "inspect_definitions_or_imports"
        else:
            route = "keep_in_subject_group"
        r["review_route"] = route
        if not r["installed"]:
            queue[route].append(r)
    # Direct consumers are the first clients one can actually exercise after refactoring.
    next_reviews = {kind: [r["module"] for r in sorted(group, key=lambda r: (
        -(1+r["direct_clients"])*(1+r["estimated_native_proof_lines_saved"])/max(1,r["new_closure"]),
        r["module"]))[:8]]
        for kind,group in queue.items()}
    result=dict(host_modules=len(host),source_modules=len(ns), host_theorems=sum(len(rows[n]) for n in host),
                source_theorems=sum(len(rows[n]) for n in ns), empty_source_modules=sum(not rows[n] for n in ns),
                symbol_weight=weight, calibration=calibration, type_checks=checks,
                exact_counts=dict(Counter(x[0] for x in pairs)),
                different_name_counts=dict(Counter(k for k,_,n,_,a in pairs if n != a)),
                native_proofs_estimated=sum("estimated_proof_lines_saved" in m for r in records for m in r["exact"]),
                estimated_native_proof_lines_saved=sum(r["estimated_native_proof_lines_saved"] for r in records),
                import_edges=dag.number_of_edges(),
                community_internal_edges=sum(membership[a]==membership[b] for a,b in dag.edges),
                modularity=nx.community.modularity(graph,communities),
                directory_modularity=nx.community.modularity(graph,baseline.values()),
                routes_remaining={k:len(v) for k,v in queue.items()}, next_reviews=next_reviews,
                groups=groups, modules=records)
    (out/"alignment.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
    print({k:v for k,v in result.items() if k not in ("modules","groups")},flush=True)


if __name__ == "__main__":
    main()
