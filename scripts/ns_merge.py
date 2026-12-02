"""Plan NS dependency waves, stage a closed batch, and verify it through Lake."""
import argparse
from collections import Counter
from contextlib import ExitStack
import fcntl
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from ns_proofs import apply_proofs

LIB = Path(__file__).resolve().parents[1]
OAI = "ReasPool.openai.OAI."
PREFIX = "ReasLib.Analysis.FluidMechanics.NavierStokes."
SCOPE = tuple(OAI + s + ".NavierStokes." for s in ("Analysis", "MathematicalPhysics"))
PINS = ("lakefile.lean", "lake-manifest.json", "lean-toolchain")
EXISTING = {
    "FiniteRankGap": "ReasLib.Analysis.FluidMechanics.NavierStokes.Stationary.FiniteRankGap",
    "StationaryContraction": "ReasLib.Analysis.FluidMechanics.NavierStokes.Stationary.Contraction",
    "HomogeneousDatum": "ReasLib.Analysis.FluidMechanics.NavierStokes.Stationary.HomogeneousDatum",
    "VelocityDetection.HeatKernelsIntegrableOnInvSqrt": "ReasLib.MeasureTheory.Integral.InvSqrt",
}


# These source modules keep their established NS import paths. Their mathematical
# implementations live in the native topic modules; legacy names are public aliases.
NATIVE_TOPICS = {
    "ForcedComputation.Flow.SecondVariationSharp": (
        "ReasLib.Analysis.ODE.Gronwall.Variation",
        "OAI.ForcedComputation",
        "90230c08853c32f6179cc5ad0b14822ed5aa1bed7dc7b38404e087c58860725c",
    ),
    "ForcedComputation.Flow.FlowVariational": (
        "ReasLib.Analysis.ODE.Flow.Variational",
        "OAI.ForcedComputation.Flow",
        "29f11ebfa8851142abba24525c87a4a95a268edf7a177405fcd393ab2f06e60c",
    ),
    "ForcedComputation.Flow.FlowMixedPartials": (
        "ReasLib.Analysis.Calculus.PartialDeriv.MixedTimeSpace",
        "OAI.ForcedComputation.Flow",
        "d48330ec86467d16dbaf745f8bebdf7d450311ca3a256e5a27ff242ada9ac597",
    ),
    "ForcedComputation.Flow.VariationBounds": (
        "ReasLib.Analysis.ODE.Gronwall.Variation",
        "OAI.ForcedComputation",
        "97f77ff45b9b33cd2176b5f5cd18237a47799a31d6b38e01f543531f5f1169e0",
    ),
    "ForcedComputation.Scalar.VolterraDifferentiation": (
        "ReasLib.MeasureTheory.Integral.Volterra.Derivative",
        "OAI.ForcedComputation",
        "7f20609aef406b30c137b110845d0e028c405076f6e60fd077146b6a170e52a2",
    ),
    "ForcedComputation.Scalar.WeaklySingularIntegral": (
        "ReasLib.MeasureTheory.Integral.Volterra.InverseSqrt",
        "OAI.ForcedComputation.WeaklySingular",
        "441cd57350ba7af03189568d56962157e92bbea74d2658f58a373be58b9e69f5",
    ),
    "VelocityDetection.IntegrableSumNormed": (
        "ReasLib.MeasureTheory.Integral.LinearCombination",
        "OAI",
        "4e054702e8498ea5fa089e888f3e79b7e8a8371b3cd511af426f05101be2784f",
    ),
    "VelocityDetection.PeriodicIntegrableSumNormed": (
        "ReasLib.MeasureTheory.Integral.LinearCombination",
        "OAI",
        "02efe9627de61d6058495b565d02fe99dcde2d26082776cfd9b6e592f4687e36",
    ),
}


def native_topic_bridge(short, text, target, credit):
    # The checked-in Lean entry point is the authoritative spelling of the old API.
    # In particular theorem statements must mention legacy kernel names for ring/simp.
    _, legacy_ns, reviewed_source = NATIVE_TOPICS[short]
    if digest(text.encode()) != reviewed_source:
        raise ValueError(f"source changed; review the native declarations for {short}")
    bridge = (LIB / path_of(target)).read_text()
    if not bridge.startswith(credit):
        raise ValueError(f"source attribution differs for {short}")
    names = [legacy_ns + "." + name for name in
             re.findall(r"(?m)^(?:@\[simp\] )?(?:theorem|lemma|def) (\w+)", text)]
    return bridge[len(credit):], names


def digest(data):
    return hashlib.sha256(data).hexdigest()


def path_of(module):
    return Path(*module.split(".")).with_suffix(".lean")


def destination(module):
    if module.startswith(SCOPE[1]):
        suffix = module.removeprefix(SCOPE[1])
        return PREFIX + ("Compat." if suffix in EXISTING else "") + suffix
    if module.startswith(SCOPE[0]):
        return PREFIX + "Analysis." + module.removeprefix(SCOPE[0])
    return PREFIX + "Support." + module.removeprefix(OAI)


def save_json(path, obj):
    temp = path.with_suffix(".json.tmp")
    temp.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n")
    temp.replace(path)


def inventory(pool, header_imports):
    seeds = sorted(".".join(p.relative_to(pool).with_suffix("").parts)
                   for s in SCOPE for p in (pool / Path(*s.rstrip(".").split("."))).rglob("*.lean"))
    if not seeds:
        raise ValueError("Navier–Stokes source trees are empty")
    todo = list(seeds)
    records = {}
    while todo:
        name = todo.pop()
        if name in records:
            continue
        data = (pool / path_of(name)).read_bytes()
        names = [".".join(parts) for _, _, parts in header_imports(data.decode())]
        deps = sorted({n for n in names if n.startswith(OAI)})
        records[name] = dict(target=destination(name), dependencies=deps, imports=names,
                             sha256=digest(data), lines=len(data.splitlines()))
        todo.extend(deps)
    if len({row["target"] for row in records.values()}) != len(records):
        raise ValueError("Duplicate target module")
    deps = {name: row["dependencies"] for name, row in records.items()}
    depth = {}
    for name in TopologicalSorter(deps).static_order():
        depth[name] = 1 + max((depth[d] for d in deps[name]), default=0)
        records[name]["wave"] = depth[name]
    return seeds, records


def closure(roots, records):
    result = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name not in result:
            result.add(name)
            todo.extend(records[name]["dependencies"])
    return result


def make_plan(pool, header_imports):
    seeds, records = inventory(pool, header_imports)
    bridged = {SCOPE[1] + name for name in EXISTING}
    inverse = SCOPE[1] + "VelocityDetection.HeatKernelsIntegrableOnInvSqrt"
    callers = [n for n in seeds if inverse in records[n]["dependencies"]]
    # Use a real, unchanged old-path client. Move its prerequisites into the pilot.
    caller = min(callers, key=lambda n: (len(closure([n], records)), records[n]["lines"], n))
    pilot = sorted(closure(records[caller]["dependencies"], records) | bridged)
    summary = dict(ns_modules=len(seeds), support_modules=len(records)-len(seeds),
                   source_lines=sum(records[n]["lines"] for n in seeds),
                   waves=dict(sorted(Counter(r["wave"] for r in records.values()).items())),
                   external_packages=sorted({i.split(".")[0] for r in records.values()
                                             for i in r["imports"] if not i.startswith(OAI)}),
                   pilot=pilot, unchanged_client=caller)
    return dict(summary=summary, modules=records)


def put(root, module, content):
    path = root / path_of(module)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(content)
    return path


def status(out, log):
    plan = json.loads((out / "plan.json").read_text())
    verified = out / "verified.json"
    if not (out / "provider").exists():
        print(json.dumps(plan["summary"], ensure_ascii=False))
        return
    pairs = {name: row["target"] for name, row in plan["modules"].items()
             if (out / "provider" / path_of(row["target"])).is_file()}
    planned = set(pairs.values())
    observed, legacy, failed = set(), set(), set()
    completed = 0
    if log:
        with log.open(errors="replace") as lines:
            for line in lines:
                if line.startswith("Build completed successfully ("):
                    completed += 1
                event = re.match(r"([✔⚠✖]) \[\d+/\d+\] (?:Built|Replayed|Building) ([\w.]+)", line)
                if event:
                    if event[1] == "✖":
                        failed.add(event[2])
                    elif event[2] in planned:
                        observed.add(event[2])
                    elif event[2] in pairs:
                        legacy.add(event[2])
    provider_done = completed >= 1 or verified.exists()
    consumer_done = completed >= 2 or verified.exists()
    print(json.dumps(dict(planned=len(planned),
                          provider_passed=len(planned) if provider_done else len(observed),
                          legacy_passed=len(planned) if consumer_done else len(legacy),
                          failed_modules=sorted(failed), provider_build=provider_done,
                          consumer_build=consumer_done, two_package_verification=verified.exists(),
                          installed=(out / "applied.json").exists()), indent=2))


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["plan", "verify", "apply", "status"])
    parser.add_argument("--pool", type=Path, default=LIB.parent / "ReasPool")
    parser.add_argument("--out", type=Path, required=True, help="new run directory, or a verified run for apply")
    choose = parser.add_mutually_exclusive_group()
    choose.add_argument("--all", action="store_true")
    choose.add_argument("--through-wave", type=int, help="verify all modules up to this dependency depth")
    choose.add_argument("--module", action="append", help="original full module name; repeat to combine closures")
    parser.add_argument("--client", action="append", default=[], help="check an unchanged downstream source in the scoped consumer")
    parser.add_argument("--build-cache", type=Path, help="reuse private Lake build artifacts across retries")
    parser.add_argument("--log", type=Path, help="Slurm log for live status")
    parser.add_argument("--snapshot", help="verify a detached checkout at this exact commit")
    args = parser.parse_args()
    branch = subprocess.check_output(["git", "-C", LIB, "branch", "--show-current"], text=True).strip()
    if args.snapshot:
        head = subprocess.check_output(["git", "-C", LIB, "rev-parse", "HEAD"], text=True).strip()
        if args.action != "verify" or branch or head != args.snapshot:
            parser.error("--snapshot requires verify in the matching detached checkout")
    elif branch != "lean-4.35":
        parser.error(f"expected lean-4.35, found {branch}")
    pool = args.pool.resolve()
    out = args.out.resolve()
    if args.action == "status":
        status(out, args.log)
        return
    if args.action == "apply":
        apply_verified(out, pool)
        return
    if args.action == "verify" and not os.environ.get("SLURM_JOB_ID"):
        parser.error("submit verify with Slurm")
    sys.path.insert(0, str(pool / "scripts"))
    from namespace import header_imports
    plan = make_plan(pool, header_imports)
    out.mkdir(parents=True, exist_ok=False)
    save_json(out / "plan.json", plan)
    print(json.dumps(plan["summary"], ensure_ascii=False), flush=True)
    if args.action == "verify":
        verify(args, pool, out, plan, header_imports)

# These four sources were already factored into curated ReasLib namespaces.
# Pin both sides before generating aliases (including the two simp lemmas).
CURATED_HASHES = {
    "FiniteRankGap": ("ea46af21a73f45f19d3f9dbd868d90bf57c66ba056b4e72deffdbfe45a88dd19", "f5aaaaf4518de98351b285249ec62134f1e4948ebe0c0398640c9a6fa6922fb1"),
    "StationaryContraction": ("ad080e7d205532b16aa035fff2c734bd72aab7ca24ad39dc40ac68733a693989", "300319b6d3f7ca47009de4428fec7f79f385dc398e2957bd70a5c356d76fc2cb"),
    "HomogeneousDatum": ("009009a3e631b612e42bbd1960136acd3aba83d35313bbc5684a96d2ec1fa261", "e14bc55168538afda220e35596a29e416e30860319e3a8476829f2558b3fcdf6"),
    "VelocityDetection.HeatKernelsIntegrableOnInvSqrt": ("c559dcb6077ed004b6024eb056be7f44e94a99674fc750418f0db3f4ab5f45e2", "44a820c046d69425aed468c7eaeaa69cffd79bb70cbd9113128e0f5cb4b53b22"),
}


def curated_bridge(short, text, provider, header_imports):
    canonical = EXISTING[short]
    data = (LIB / path_of(canonical)).read_bytes()
    if (digest(text.encode()), digest(data)) != CURATED_HASHES[short]:
        raise ValueError(f"curated source changed; review aliases for {short}")
    put(provider, canonical, data)
    source_ns, target_ns = "OAI.StationaryNS", "ReasLib.NavierStokes.Stationary"
    if short.startswith("VelocityDetection."):
        source_ns, target_ns = "OAI.VelocityDetection.HeatKernels", "ReasLib.MeasureTheory"
    imports = ["import " + ".".join(parts) for _, _, parts in header_imports(text)]
    lines = [*imports, "import Batteries.Tactic.Alias", "import " + canonical,
             "", "noncomputable section", "namespace " + source_ns]
    names = []
    for attr, kind, name in re.findall(r"(?m)^(@\[simp\] )?(theorem|def|abbrev) (\w+)", text):
        decl = "abbrev" if kind == "abbrev" else "alias"
        lines.append(f"{attr}{decl} {name} := _root_.{target_ns}.{name}")
        names.append(source_ns + "." + name)
    count = {"FiniteRankGap": 6, "StationaryContraction": 17, "HomogeneousDatum": 26,
             "VelocityDetection.HeatKernelsIntegrableOnInvSqrt": 2}[short]
    if len(names) != count:
        raise ValueError(f"incomplete curated API for {short}")
    lines.extend(["end " + source_ns, "end", ""])
    return "\n".join(lines), names


def stage_pool_consumer(pool, workspace, manifest, local_library, support, stage_package_sources):
    """Use ReasPool's actual NS target plus explicit paths for the out-of-scope support wrappers."""
    original = json.loads((pool / "lake-manifest.json").read_text())
    packages = Path(original["packagesDir"])
    shared = {pkg["name"].strip("«»"): pkg for pkg in manifest["packages"]}
    root_packages = []
    for pkg in original["packages"]:
        name = pkg["name"].strip("«»")
        own = shared.pop(name, None)
        if own is None:
            stage_package_sources(pool / packages / name, workspace / packages / name)
        elif (own["url"], own["rev"]) != (pkg["url"], pkg["rev"]):
            raise ValueError(f"conflicting pin for {name}")
        root_packages.append(pkg)
    root_packages += [local_library, *(dict(p, inherited=True) for p in shared.values())]
    save_json(workspace / "lake-manifest.json", dict(original, packages=root_packages))
    shutil.copyfile(pool / "ReasPool.lean", workspace / "ReasPool.lean")
    (workspace / "upstream").symlink_to(pool / "upstream", target_is_directory=True)
    cfg = (pool / "lakefile.toml").read_text()
    cfg += ('\n[[require]]\nname = "ReasLib"\npath = "../provider"\n'
            '[[lean_lib]]\nname = "NSMergeClient"\n'
            '[[lean_lib]]\nname = "NSMergeSupport"\nglobs = ' + json.dumps(sorted(support)) + '\n')
    (workspace / "lakefile.toml").write_text(cfg)


def stage_host_imports(modules, provider, curated, header_imports):
    """Supply native ReasLib imports in the scoped producer and pin their sources."""
    pending = list(modules)
    while pending:
        name = pending.pop()
        if (provider / path_of(name)).is_file():
            continue
        data = (LIB / path_of(name)).read_bytes()
        put(provider, name, data)
        curated[name] = digest(data)
        pending.extend(".".join(parts) for _, _, parts in header_imports(data.decode())
                       if parts[0] == "ReasLib")


def verify(args, pool, out, plan, header_imports):
    from priority_build import restore_mathlib, stage_package_sources
    manifest = json.loads((LIB / "lake-manifest.json").read_text())
    source_lock = json.loads((pool / "lake-manifest.json").read_text())
    def math_pins(lock):
        return {p["name"]: p["rev"] for p in lock["packages"] if p["name"] in {"mathlib", "batteries"}}
    toolchain = (LIB / "lean-toolchain").read_text().strip()
    if toolchain != (pool / "lean-toolchain").read_text().strip() or math_pins(manifest) != math_pins(source_lock):
        raise ValueError("Lean or Mathlib/Batteries revisions differ between source and target")
    records = plan["modules"]
    summary = plan["summary"]
    if args.all:
        selected = set(records)
    elif args.module:
        selected = closure(args.module, records)
    elif args.through_wave is not None:
        if not 1 <= args.through_wave <= max(row["wave"] for row in records.values()):
            raise ValueError("wave outside the measured dependency range")
        selected = {n for n, row in records.items() if row["wave"] <= args.through_wave}
    else:
        selected = set(summary["pilot"])
    caller = summary["unchanged_client"]
    test_client = set(records[caller]["dependencies"]) <= selected
    provider, consumer = out / "provider", out / "consumer"
    provider.mkdir()
    consumer.mkdir()
    pins = {f: digest((LIB / f).read_bytes()) for f in PINS}
    head = subprocess.check_output(["git", "-C", LIB, "rev-parse", "HEAD"], text=True).strip()
    api = []
    audit_rows = []
    sources = {}
    targets = {}
    curated = {}
    host_imports = set()
    origin = subprocess.check_output(["git", "-C", pool / "upstream/openai", "rev-parse", "HEAD"],
                                     text=True).strip()
    for name in sorted(selected):
        raw = (pool / path_of(name)).read_bytes()
        sources[name] = digest(raw)
        if sources[name] != records[name]["sha256"]:
            raise ValueError(f"source changed since planning: {name}")
        upstream = path_of(name.removeprefix("ReasPool.openai."))
        credit = f"/- Adapted from openai/math, lean/{upstream} at {origin} (Apache 2.0). -/\n"
        target = records[name]["target"]
        text = raw.decode()
        short = name.removeprefix(SCOPE[1])
        if short in NATIVE_TOPICS or short in EXISTING:
            if short in NATIVE_TOPICS:
                moved, names = native_topic_bridge(short, text, target, credit)
                host_imports.add(NATIVE_TOPICS[short][0])
            else:
                moved, names = curated_bridge(short, text, provider, header_imports)
                curated[EXISTING[short]] = CURATED_HASHES[short][1]
            api.extend(names)
            old_olean = pool / ".lake/namespaced/openai/.lake/build/lib/lean" / path_of(name).with_suffix(".olean")
            audit_rows.append("\t".join([str(old_olean), name, *names]))
        else:
            patch = LIB / "scripts/ns_merge_patches" / path_of(name.removeprefix(OAI)).with_suffix(".patch")
            if patch.is_file():
                text = subprocess.check_output(["patch", "--batch", "--silent", "--fuzz=0", "--output=-",
                                                pool / path_of(name), patch]).decode()
            recipe = patch.with_suffix(".proofs")
            if recipe.is_file():
                text = apply_proofs(text, recipe, header_imports)
            moved = text
            for start, end, parts in reversed(list(header_imports(text))):
                imported = ".".join(parts)
                if parts[0] == "ReasLib":
                    host_imports.add(imported)
                if imported in records:
                    moved = moved[:start] + records[imported]["target"] + moved[end:]
        output = (credit + moved).encode()
        put(provider, target, output)
        targets[target] = digest(output)
        put(consumer, name, f"import {target}\n".encode())
    stage_host_imports(host_imports, provider, curated, header_imports)
    if test_client:
        content = (pool / path_of(caller)).read_bytes()
        if digest(content) != records[caller]["sha256"]:
            raise ValueError("consumer changed since planning")
        sources[caller] = digest(content)
        if caller not in selected:
            put(consumer, caller, content)
        else:
            # Keep the legacy wrapper at its real import path. Elaborate the
            # unchanged client separately in the same downstream environment.
            (consumer / "UnmodifiedClient.lean").write_bytes(content)
    original_clients = []
    for idx, client in enumerate(args.client):
        if client not in records or client == caller:
            raise ValueError(f"expected an additional downstream module: {client}")
        if not set(records[client]["dependencies"]) <= selected | set(args.client):
            raise ValueError(f"client dependencies missing from the selected batch: {client}")
        content = (pool / path_of(client)).read_bytes()
        sources[client] = digest(content)
        if sources[client] != records[client]["sha256"]:
            raise ValueError(f"client changed since planning: {client}")
        if client in selected:
            filename = f"OriginalBatchClient{idx}.lean"
            (consumer / filename).write_bytes(content)
            original_clients.append(filename)
        else:
            put(consumer, client, content)
    check = "NSMergeClient"
    imports = ([caller] if test_client else []) + sorted(n for n in selected
                                                   if n.removeprefix(SCOPE[1]) in (EXISTING.keys() | NATIVE_TOPICS.keys()))
    put(consumer, check, ("".join(f"import {n}\n" for n in imports)
                          + "".join(f"#check {n}\n" for n in api)).encode())

    with ExitStack() as stack:
        work = Path(stack.enter_context(TemporaryDirectory(prefix="ns-merge-", dir="/tmp")))
        p, c = work / "provider", work / "consumer"
        shutil.copytree(provider, p)
        shutil.copytree(consumer, c)
        for pin in PINS:
            shutil.copyfile(LIB / pin, p / pin)
        if args.build_cache:
            cache = args.build_cache.resolve()
            cache.mkdir(parents=True, exist_ok=True)
            writer = stack.enter_context((cache / "writer.lock").open("a"))
            fcntl.flock(writer, fcntl.LOCK_EX | fcntl.LOCK_NB)
            for workspace in (p, c):
                artifacts = cache / workspace.name
                artifacts.mkdir(exist_ok=True)
                (workspace / ".lake").mkdir(exist_ok=True)
                (workspace / ".lake/build").symlink_to(artifacts, target_is_directory=True)
        # Use the actual ReasLib package name, options and locks in a scoped build.
        (p / "ReasLib.lean").touch()
        packages = Path(manifest["packagesDir"])
        for pkg in manifest["packages"]:
            name = pkg["name"].strip("«»")
            stage_package_sources(LIB / packages / name, p / packages / name)
        env = dict(os.environ, ELAN_TOOLCHAIN=toolchain,
                   LEAN_NUM_THREADS=os.environ["SLURM_CPUS_PER_TASK"], LAKE_ARTIFACT_CACHE="false")
        restore_mathlib(pool / packages / "mathlib/.lake/build/bin/cache", p, packages, env)
        lake = ["lake", "--no-ansi", "build"]
        subprocess.run(lake + ["ReasLib"], cwd=p, env=env, check=True)
        (c / ".lake").mkdir(exist_ok=True)
        (c / packages).symlink_to(p / packages, target_is_directory=True)
        shutil.copyfile(p / "lean-toolchain", c / "lean-toolchain")
        (c / "lakefile.toml").write_text(
            'name = "NSConsumer"\n[[require]]\nname = "ReasLib"\npath = "../provider"\n'
            '[[lean_lib]]\nname = "ReasPool"\nglobs = ["ReasPool.+"]\n'
            '[[lean_lib]]\nname = "NSMergeClient"\n')
        lock = dict(manifest, name="NSConsumer", packages=[
            dict(name="ReasLib", type="path", dir="../provider", scope="", configFile="lakefile.lean",
                 manifestFile="lake-manifest.json", inherited=False),
            *(dict(pkg, inherited=True) for pkg in manifest["packages"])])
        if args.all:
            stage_pool_consumer(pool, c, manifest, lock["packages"][0],
                                (n for n in selected if not n.startswith(SCOPE)), stage_package_sources)
            consumer_targets = ["NavierStokes", "NSMergeSupport", "NSMergeClient"]
        else:
            save_json(c / "lake-manifest.json", lock)
            consumer_targets = ["ReasPool", "NSMergeClient"]
        print("Consumer Lake targets: " + ", ".join(consumer_targets), flush=True)
        subprocess.run(lake + consumer_targets, cwd=c, env=env, check=True)
        if test_client and caller in selected:
            subprocess.run(["lake", "env", "lean", "UnmodifiedClient.lean"], cwd=c, env=env, check=True)
        for filename in original_clients:
            print(f"Elaborating unchanged caller {filename}", flush=True)
            subprocess.run(["lake", "env", "lean", filename], cwd=c, env=env, check=True)
        if audit_rows:
            audit = out / "audit.tsv"
            audit.write_text("\n".join(audit_rows) + "\n")
            subprocess.run(["lake", "env", "lean", "--run", LIB / "scripts/ns_merge_audit.lean", audit],
                           cwd=c, env=env, check=True)
    receipt = dict(branch="lean-4.35", head=head, upstream=origin, pins=pins,
                   job=os.environ["SLURM_JOB_ID"], sources=sources, curated=curated,
                   targets=targets, aliases=api, unchanged_client=caller if test_client else None,
                   consumer_targets=consumer_targets, additional_clients=args.client)
    save_json(out / "verified.json", receipt)
    print(f"Verified {len(targets)} target modules and {len(api)} legacy names", flush=True)


def apply_verified(out, pool):
    from tempfile import NamedTemporaryFile
    receipt = json.loads((out / "verified.json").read_text())
    head = subprocess.check_output(["git", "-C", LIB, "rev-parse", "HEAD"], text=True).strip()
    subprocess.run(["git", "-C", LIB, "merge-base", "--is-ancestor", receipt["head"], head], check=True)
    entries = [(LIB / f, h) for f, h in receipt["pins"].items()]
    entries += [(LIB / path_of(n), h) for n, h in receipt["curated"].items()]
    entries += [(pool / path_of(n), h) for n, h in receipt["sources"].items()]
    targets = receipt["targets"]
    entries += [(out / "provider" / path_of(n), h) for n, h in targets.items()]
    lock = LIB / ".lake/ns-merge.lock"
    lock.parent.mkdir(exist_ok=True)
    with lock.open("a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        for path, expected in entries:
            if digest(path.read_bytes()) != expected:
                raise ValueError(f"input changed: {path}")
        for n, h in targets.items():
            path = LIB / path_of(n)
            if path.exists() and digest(path.read_bytes()) != h:
                raise ValueError(f"existing target differs: {path}")
        for n, h in targets.items():
            path = LIB / path_of(n)
            if path.exists():
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            with NamedTemporaryFile(dir=path.parent) as tmp:
                content = (out / "provider" / path_of(n)).read_bytes()
                if digest(content) != h:
                    raise ValueError(f"candidate changed: {n}")
                tmp.write(content)
                tmp.flush()
                os.fchmod(tmp.fileno(), 0o644)
                os.link(tmp.name, path)
        save_json(out / "applied.json", targets)
    print(f"Installed {len(targets)} verified target modules in {LIB}")


if __name__ == "__main__":
    run()
