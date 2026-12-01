"""Durable Slurm queue for reviewed NS commits on the local lean-4.35 branch."""
import argparse
from contextlib import contextmanager
from collections import Counter
from datetime import date
from graphlib import TopologicalSorter
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import time

LIB = Path(__file__).resolve().parents[1]
POOL = LIB.parent / "ReasPool"
ROOT = POOL / ".lake/ns-service"
QUEUE = ROOT / "requests"
TREE = ROOT / "checkout"
LEDGER = LIB.parent / "work/NS-迁移清单.md"
BRANCH = "lean-4.35"
ACTIVE = {"PENDING", "RUNNING", "CONFIGURING", "COMPLETING", "SUSPENDED", "REQUEUED", "RESIZING"}
TRANSIENT = {"NODE_FAIL", "PREEMPTED", "BOOT_FAIL"}


def output(*args, cwd=LIB):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def atomic(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, path)


def save(path, data):
    atomic(path, (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode())


@contextmanager
def lock(path):
    with path.open("a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


def git(*args, cwd=LIB):
    return output("git", *args, cwd=cwd)


def commit(rev):
    return git("rev-parse", "--verify", "--end-of-options", rev + "^{commit}")


def verify_pins(base, candidate):
    from ns_merge import PINS
    changed = git("diff", "--name-only", base, candidate, "--", *PINS)
    require(not changed, f"NS batches must use the baseline Lake configuration: {changed}")


def branch_guard():
    require(git("branch", "--show-current") == BRANCH, f"expected {BRANCH}")


def clean(tree):
    for flags in ([], ["--cached"]):
        subprocess.run(["git", "diff", "--quiet", *flags, "--"], cwd=tree, check=True)
    extra = git("ls-files", "--others", "--exclude-standard", "--", "ReasLib", "ReasLib.lean", cwd=tree)
    require(not any(name.endswith(".lean") for name in extra.splitlines()), f"untracked library source: {extra}")


def enqueue(args):
    branch_guard()
    sha = commit(args.commit)
    modules = sorted(set(args.module))
    clients = sorted(set(args.client))
    for mod in modules + clients:
        require(re.fullmatch(r"ReasPool\.openai\.OAI(?:\.[\w']+)+", mod), f"invalid module {mod}")
    batch = QUEUE / sha
    with lock(ROOT / "queue.lock"):
        if (batch / "spec.json").exists():
            spec = read(batch / "spec.json")
            require(spec["modules"] == modules and spec["clients"] == clients and
                    (not args.base or commit(args.base) == spec["base"]), "existing request differs")
        else:
            base = commit(args.base or "HEAD")
            register(sha, base, modules, clients)
    print(batch)


def register(sha, base, modules, clients, automatic=False):
    """Record a pinned candidate while the caller holds queue.lock."""
    batch = QUEUE / sha
    require(base != sha, "candidate already at base")
    git("merge-base", "--is-ancestor", base, sha)
    verify_pins(base, sha)
    git("update-ref", "refs/ns-service/" + sha, sha)
    batch.mkdir(exist_ok=True)
    save(batch / "spec.json", dict(candidate=sha, base=base, modules=modules, clients=clients,
                                   automatic=automatic, created=time.time(), since=str(date.today())))


def scheduler(job, name, since):
    selector = ["-j", job] if job else ["--name", name]
    live = output("squeue", "-h", "-u", os.environ["USER"], "--name", name, "-o", "%i|%T")
    records = output("sacct", "-X", "-n", "-P", "-S", since, *selector, "-o", "JobIDRaw,State")
    states = {}
    for line in (records + "\n" + live).splitlines():
        parts = line.split("|")
        if len(parts) >= 2 and parts[0].isdigit():
            states[parts[0]] = parts[1].split()[0].rstrip("+")
    if job:
        return job, states.get(job, "")
    return max(states.items(), key=lambda p: int(p[0]), default=("", ""))


def dispatch():
    branch_guard()
    with lock(ROOT / "queue.lock"):
        for p in sorted(QUEUE.glob("*/spec.json"), key=lambda p: p.stat().st_mtime_ns):
            b, spec = p.parent, read(p)
            if (b / "done.json").exists() or (b / "blocked.json").exists():
                continue
            attempt = read(b / "attempt.json") if (b / "attempt.json").exists() else {}
            number = attempt.get("number", 1)
            name = f"nsq-{b.name[:12]}-{number}"
            if attempt.get("intent"):
                job, state = scheduler(attempt.get("job", ""), name, spec["since"])
                if job and attempt.get("job") != job:
                    attempt["job"] = job
                    save(b / "attempt.json", attempt)
                if not state:
                    # A successful query on both controllers must find the job
                    # before an ambiguous submission can be retried automatically.
                    if "missing_since" not in attempt:
                        attempt["missing_since"] = time.time()
                        save(b / "attempt.json", attempt)
                    elif time.time() - attempt["missing_since"] > 300:
                        save(b / "blocked.json", {"reason": "job unconfirmed in squeue and sacct",
                                                  "name": name, "job": job})
                        continue
                    return
                if attempt.pop("missing_since", None) is not None:
                    save(b / "attempt.json", attempt)
                if state in ACTIVE:
                    return
                unfinished_release = (b / "release.json").is_file() and commit("HEAD") == spec["candidate"]
                if (state in TRANSIENT or unfinished_release) and number < 3:
                    save(b / "attempt.json", {"number": number + 1})
                else:
                    where = read(b / "progress.json") if (b / "progress.json").is_file() else {}
                    save(b / "blocked.json", dict(where, job=job, reason=state + " without release receipt",
                                                  slurm_log=str(b / f"slurm-{job}.log")))
                continue
            if commit("HEAD") not in (spec["base"], spec["candidate"]):
                # An explicitly chained batch can wait for the earlier release.
                parent = QUEUE / spec["base"] / "spec.json"
                if parent.exists() and not (parent.parent / "done.json").exists():
                    if spec.get("automatic") and (parent.parent / "blocked.json").exists():
                        save(b / "blocked.json", {"reason": "prerequisite superseded", "base": spec["base"]})
                        continue
                    reason = "prerequisite blocked" if (parent.parent / "blocked.json").exists() else "prerequisite queued"
                    waiting = {"reason": reason, "base": spec["base"]}
                    if not (b / "waiting.json").exists() or read(b / "waiting.json") != waiting:
                        save(b / "waiting.json", waiting)
                    continue
                reason = "base superseded" if spec.get("automatic") else "branch base moved; review a rebased candidate"
                save(b / "blocked.json", {"reason": reason})
                continue
            (b / "waiting.json").unlink(missing_ok=True)
            attempt = {"number": number, "intent": time.time(), "name": name}
            save(b / "attempt.json", attempt)
            cmd = [sys.executable, "-Bu", __file__, "worker", b.name]
            job = output("sbatch", "--parsable", "--no-requeue", "-p", "AMD", "-c", "64", "--mem=320G",
                         "-t", "06:00:00", "-J", name, "-o", str(b / "slurm-%j.log"),
                         "--chdir", str(LIB), "--wrap", "exec " + shlex.join(cmd))
            job = job.split(";")[0]
            require(job.isdigit(), f"unrecognized sbatch response {job}")
            attempt["job"] = job
            save(b / "attempt.json", attempt)
            print("submitted", job, b.name)
            return


@contextmanager
def host_lock(run):
    path = LIB / ".lake/migration/checkout.lock"
    path.parent.mkdir(parents=True, exist_ok=True)
    for _ in range(360):
        try:
            path.symlink_to(run, target_is_directory=True)
            break
        except FileExistsError:
            # A previous service worker can only leave its marker after losing
            # the worker flock. Other tools own ordinary directories here.
            if path.is_symlink():
                owner = path.readlink()
                if (owner.parent.parent == QUEUE and re.fullmatch(r"[a-f0-9]{40}", owner.parent.name)
                        and owner.name.startswith("run-")):
                    path.unlink()
                    continue
            time.sleep(10)
    else:
        raise TimeoutError(f"checkout busy: {path}")
    try:
        yield
    finally:
        path.unlink()


def stage(b, run, name, cmd, cwd):
    save(b / "progress.json", {"job": os.environ["SLURM_JOB_ID"], "stage": name, "log": str(run / (name + ".log"))})
    print(name, flush=True)
    with (run / (name + ".log")).open("w") as stream:
        print(shlex.join(map(str, cmd)), file=stream, flush=True)
        subprocess.run(cmd, cwd=cwd, check=True, stdout=stream, stderr=subprocess.STDOUT)


def release(b, spec):
    pending = b / "release.json"
    release = read(pending)
    require((release["base"], release["candidate"]) == (spec["base"], spec["candidate"]) and
            Path(release["run"]).parent == b, "release receipt belongs to a different request")
    branch_guard()
    clean(LIB)
    head = commit("HEAD")
    require(head in (spec["base"], spec["candidate"]), "branch advanced; rebase required")
    report = (Path(release["run"]) / "ledger.md").read_bytes()
    require(hashlib.sha256(report).hexdigest() == release["report"], "ledger draft changed")
    before = LEDGER.read_bytes()
    prior = hashlib.sha256(before).hexdigest()
    require(prior in (release["previous"], release["report"]), "ledger edited during release")
    if head == spec["base"]:
        git("merge", "--ff-only", "--no-overwrite-ignore", spec["candidate"])
    if prior != release["report"]:
        archive = LEDGER.with_name("NS-迁移清单-" + release["previous"][:12] + ".md")
        if archive.exists():
            require(archive.read_bytes() == before, "ledger archive differs")
        else:
            atomic(archive, before)
        atomic(LEDGER, report)
    save(b / "done.json", release)
    print("released", spec["candidate"], flush=True)


def worker(batch):
    require(re.fullmatch(r"[a-f0-9]{40}", batch), "invalid batch")
    require(os.environ.get("SLURM_JOB_ID"), "worker requires Slurm")
    b = QUEUE / batch
    spec = read(b / "spec.json")
    with lock(ROOT / "worker.lock"):
        if (b / "done.json").exists():
            return
        branch_guard()
        run = Path(tempfile.mkdtemp(prefix="run-" + os.environ["SLURM_JOB_ID"] + "-", dir=b))
        if (b / "release.json").is_file() and commit("HEAD") == batch:
            with host_lock(run), lock(LIB / ".lake/ns-merge.lock"):
                release(b, spec)
            return
        require(commit("HEAD") == spec["base"], "base moved before build")
        verify_pins(spec["base"], batch)
        save(b / "progress.json", {"job": os.environ["SLURM_JOB_ID"], "stage": "checkout",
                                   "log": str(b / ("slurm-" + os.environ["SLURM_JOB_ID"] + ".log"))})
        print("checkout", batch, flush=True)
        if not TREE.exists():
            git("worktree", "add", "--detach", str(TREE), batch)
        else:
            clean(TREE)
            require(not git("branch", "--show-current", cwd=TREE), "checkout is not detached")
            git("checkout", "--detach", batch, cwd=TREE)
        require(git("rev-parse", "HEAD", cwd=TREE) == batch, "wrong checkout")
        lake = TREE / ".lake"
        lake.mkdir(exist_ok=True)
        for entry in ("packages", "build"):
            p = lake / entry
            target = LIB / ".lake" / entry
            if not p.is_symlink():
                p.symlink_to(target, target_is_directory=True)
            require(p.resolve(strict=True) == target.resolve(strict=True), f"unexpected {p}")
        os.environ.update(LEAN_NUM_THREADS=os.environ["SLURM_CPUS_PER_TASK"], LAKE_ARTIFACT_CACHE="false")
        for kind in ("local", "full"):
            options = ["--all"] if kind == "full" else [
                value for flag, names in [("--module", spec["modules"]), ("--client", spec["clients"])]
                for n in names for value in (flag, n)]
            cache = POOL / ".lake/ns-integration" / ("cache-full" if kind == "full" else "cache-pilot")
            stage(b, run, kind, [sys.executable, "-Bu", TREE / "scripts/ns_merge.py", "verify",
                  "--snapshot", batch, "--pool", POOL, "--out", run / kind, "--build-cache", cache, *options], TREE)
        with host_lock(run), lock(LIB / ".lake/ns-merge.lock"):
            branch_guard()
            clean(LIB)
            require(commit("HEAD") == spec["base"], "base moved during verification")
            stage(b, run, "cache", [sys.executable, "-B", LIB / "scripts/ns_service_cache.py",
                  POOL / ".lake/ns-integration/cache-full", LIB / ".lake/build", TREE,
                  spec["base"], batch, run / "full"], TREE)
            stage(b, run, "host", ["lake", "--no-ansi", "build", "ReasLib"], TREE)
            clean(TREE)
            prior = hashlib.sha256(LEDGER.read_bytes()).hexdigest()
            stage(b, run, "ledger", [sys.executable, "-B", TREE / "scripts/ns_service_ledger.py",
                  LIB, POOL, LEDGER, b / "spec.json", run, prior], TREE)
            save(b / "release.json", dict(candidate=batch, base=spec["base"], run=str(run), previous=prior,
                                           report=hashlib.sha256((run / "ledger.md").read_bytes()).hexdigest(),
                                           job=os.environ["SLURM_JOB_ID"]))
            release(b, spec)


def ready_candidates(limit):
    """Rank the dependency frontier of the last landed inventory at the current branch."""
    from ns_merge import path_of
    branch_guard()
    releases = sorted(QUEUE.glob("*/done.json"), key=lambda p: p.stat().st_mtime_ns, reverse=True)
    for path in releases:
        release = read(path)
        if subprocess.run(["git", "merge-base", "--is-ancestor", release["candidate"], "HEAD"],
                          cwd=LIB).returncode == 0:
            break
    else:
        print("No published service batch on the current branch.")
        return
    records = read(Path(release["run"]) / "full/plan.json")["modules"]
    files = set(git("ls-tree", "-r", "--name-only", release["candidate"], "--",
                    "ReasLib/Analysis/FluidMechanics/NavierStokes").splitlines())
    installed = {n for n, r in records.items() if str(path_of(r["target"])) in files}
    before = set(read(path.parent / "spec.json")["modules"])
    pending = set(records) - installed
    users = Counter(dep for n in pending for dep in records[n]["dependencies"])
    frontier = []
    covered = set()
    graph = {n: r["dependencies"] for n, r in records.items()}
    for n in TopologicalSorter(graph).static_order():
        if all(d in covered for d in graph[n]):
            if n in installed:
                covered.add(n)
            else:
                frontier.append(n)

    def score(n):
        recent = len(set(records[n]["dependencies"]) & before)
        return (-recent, -users[n], records[n]["lines"], n)
    print(f"inventory {release['candidate'][:12]}, branch {commit('HEAD')[:12]}, "
          f"{len(installed)}/{len(records)} landed, {len(frontier)} ready for review")
    print("recent_deps  pending_direct_users  lines  source_module")
    for n in sorted(frontier, key=score)[:limit]:
        recent, count, lines, _ = score(n)
        print(f"{-recent:11}  {-count:20}  {lines:5}  {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    add = sub.add_parser("enqueue")
    add.add_argument("commit")
    add.add_argument("--module", required=True, action="append")
    add.add_argument("--client", default=[], action="append")
    add.add_argument("--base")
    for action in ("worker", "retry"):
        sub.add_parser(action).add_argument("batch")
    sub.add_parser("start").add_argument("--batch-size", type=int, default=48)
    sub.add_parser("stop")
    sub.add_parser("tick")
    sub.add_parser("status")
    sub.add_parser("next").add_argument("--limit", type=int, default=12)
    a = parser.parse_args()
    QUEUE.mkdir(parents=True, exist_ok=True)
    if a.action == "enqueue":
        enqueue(a)
    elif a.action in ("tick", "start", "stop"):
        from ns_batches import refill
        branch_guard()
        if a.action in ("start", "stop"):
            with lock(ROOT / "refill.lock"):
                config = ROOT / "continuous.json"
                if a.action == "stop":
                    save(config, {"enabled": False})
                    return
                require(a.batch_size > 0, "batch size must be positive")
                save(config, {"enabled": True, "size": a.batch_size})
        refill(sys.modules[__name__])
        dispatch()
    elif a.action == "next":
        require(a.limit > 0, "limit must be positive")
        ready_candidates(a.limit)
    elif a.action == "worker":
        worker(a.batch)
    elif a.action == "retry":
        require(re.fullmatch(r"[a-f0-9]{40}", a.batch), "expected full batch SHA")
        b = QUEUE / a.batch
        with lock(ROOT / "queue.lock"):
            require((b / "blocked.json").exists(), "only blocked batches can be retried")
            prior = read(b / "attempt.json") if (b / "attempt.json").exists() else {}
            if prior.get("intent"):
                _, state = scheduler(prior.get("job", ""), prior["name"], read(b / "spec.json")["since"])
                require(state not in ACTIVE, "previous job still active")
            n = prior.get("number", 0)
            save(b / "attempt.json", {"number": n + 1})
            (b / "blocked.json").unlink()
    else:
        for path in ("continuous.json", "feed.json"):
            if (ROOT / path).is_file():
                print(path, json.dumps(read(ROOT / path), ensure_ascii=False))
        for spec in sorted(QUEUE.glob("*/spec.json")):
            b = spec.parent
            attempt = read(b / "attempt.json") if (b / "attempt.json").is_file() else {}
            for state in ("done", "blocked", "waiting", "progress", "attempt", "spec"):
                p = b / (state + ".json")
                if p.exists():
                    value = read(p)
                    if state == "progress" and value["job"] != attempt.get("job"):
                        continue
                    print(b.name[:12], state, json.dumps(value, ensure_ascii=False))
                    break


if __name__ == "__main__":
    main()
