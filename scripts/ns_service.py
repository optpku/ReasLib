"""Durable Slurm queue for reviewed NS commits on the local lean-4.35 branch."""
import argparse
from contextlib import contextmanager
from datetime import date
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


def branch_guard():
    require(git("branch", "--show-current") == BRANCH, f"expected {BRANCH}")


def clean(tree):
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=tree, check=True)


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
            require(base != sha, "candidate already at base")
            git("merge-base", "--is-ancestor", base, sha)
            git("update-ref", "refs/ns-service/" + sha, sha)
            batch.mkdir(exist_ok=True)
            save(batch / "spec.json", dict(candidate=sha, base=base, modules=modules, clients=clients,
                                           created=time.time(), since=str(date.today())))
    print(batch)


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
                if not job and time.time() - attempt["intent"] > 300:
                    save(b / "blocked.json", {"reason": "submission unconfirmed in squeue and sacct",
                                              "name": name})
                    continue
                if state in ACTIVE or not state:
                    # Keep an ambiguous submission for reconciliation, never submit it twice.
                    return
                if state in TRANSIENT and number < 3:
                    save(b / "attempt.json", {"number": number + 1})
                else:
                    save(b / "blocked.json", {"job": job, "reason": state + " without release receipt"})
                continue
            if commit("HEAD") not in (spec["base"], spec["candidate"]):
                # An explicitly chained batch can wait for the earlier release.
                parent = QUEUE / spec["base"] / "spec.json"
                if parent.exists() and not (parent.parent / "done.json").exists():
                    continue
                save(b / "blocked.json", {"reason": "branch base moved; review a rebased candidate"})
                continue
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
                if owner.parent.parent.parent == QUEUE and owner.name.startswith("run-"):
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
            stage(b, run, "host", ["lake", "--no-ansi", "build", "ReasLib"], TREE)
            clean(TREE)
            prior = hashlib.sha256(LEDGER.read_bytes()).hexdigest()
            stage(b, run, "ledger", [sys.executable, "-B", TREE / "scripts/ns_service_ledger.py",
                  LIB, POOL, LEDGER, b / "spec.json", run, prior], TREE)
            save(b / "release.json", dict(candidate=batch, base=spec["base"], run=str(run), previous=prior,
                                           report=hashlib.sha256((run / "ledger.md").read_bytes()).hexdigest(),
                                           job=os.environ["SLURM_JOB_ID"]))
            release(b, spec)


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
    sub.add_parser("tick")
    sub.add_parser("status")
    a = parser.parse_args()
    QUEUE.mkdir(parents=True, exist_ok=True)
    if a.action == "enqueue":
        enqueue(a)
    elif a.action == "tick":
        dispatch()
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
        for spec in sorted(QUEUE.glob("*/spec.json")):
            b = spec.parent
            for state in ("done", "blocked", "progress", "attempt", "spec"):
                p = b / (state + ".json")
                if p.exists():
                    print(b.name[:12], state, json.dumps(read(p), ensure_ascii=False))
                    break


if __name__ == "__main__":
    main()
