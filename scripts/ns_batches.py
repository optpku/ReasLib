"""Feed the NS release queue from its most recent verified full provider."""
from collections import Counter
from pathlib import Path
import os
import subprocess
import tempfile

from ns_merge import closure, digest, path_of


def choose(records, installed, previous, excluded, size):
    """Fill one dependency-closed batch around the strongest available topic."""
    remaining = set(records) - installed - excluded
    users = Counter(d for n in remaining for d in records[n]["dependencies"])
    available = set(installed)
    selected = []
    recent = set(previous)
    while len(selected) < size:
        ready = [n for n in remaining if available.issuperset(records[n]["dependencies"])]
        if not ready:
            break

        def rank(n):
            parts = n.split(".")[:-1]
            anchor = selected[0].split(".")[:-1] if selected else []
            shared = next((i for i, pair in enumerate(zip(parts, anchor)) if pair[0] != pair[1]),
                          min(len(parts), len(anchor)))
            deps = set(records[n]["dependencies"])
            return (-shared, -len(deps & recent), -users[n], records[n]["lines"], n)

        name = min(ready, key=rank)
        selected.append(name)
        available.add(name)
        remaining.remove(name)
        recent.add(name)
    return selected


def clients_for(records, selected, default_client):
    scope = closure(selected, records)
    touched = set(selected)
    clients = []
    for n, r in records.items():
        deps = set(r["dependencies"])
        if n not in scope and n != default_client and deps & touched and deps <= scope:
            clients.append(n)
    if not clients:
        # A closed batch can contain its own best callers. Elaborate these
        # original files in separate Lean processes against the legacy imports.
        clients = [n for n in selected if n != default_client and set(records[n]["dependencies"]) & touched]
    return sorted(clients, key=lambda n: (-len(set(records[n]["dependencies"]) & touched),
                                          records[n]["lines"], n))[:3]


def make_commit(lib, base, files, message):
    """Use a private index so preparing a batch cannot touch the checked-out branch."""
    def git(*args, data=None):
        return subprocess.check_output(["git", *args], cwd=lib, env=env, input=data).decode().strip()

    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))
        git("read-tree", base)
        changes = []
        for path, data in sorted(files.items()):
            blob = git("hash-object", "-w", "--stdin", data=data)
            changes.append(f"100644 {blob}\t{path}\0")
        git("update-index", "-z", "--index-info", data="".join(changes).encode())
        return git("commit-tree", git("write-tree"), "-p", base, "-m", message)


def latest_release(service, base):
    for path in sorted(service.QUEUE.glob("*/done.json"), key=lambda p: p.stat().st_mtime_ns, reverse=True):
        release = service.read(path)
        if subprocess.run(["git", "merge-base", "--is-ancestor", release["candidate"], base],
                          cwd=service.LIB, check=False).returncode == 0:
            return release, service.read(path.parent / "spec.json")
    raise ValueError("a published full NS receipt is required")


def prepare(service, base, size, excluded, failures=(), previous=None):
    from ns_merge import PREFIX, destination

    release, last = latest_release(service, base)
    full = Path(release["run"]) / "full"
    receipt = service.read(full / "verified.json")
    plan = service.read(full / "plan.json")
    records = plan["modules"]
    service.require(receipt["head"] == release["candidate"], "full receipt commit differs")
    service.verify_pins(receipt["head"], base)
    files = set(service.git("ls-tree", "-r", "--name-only", base, "--", PREFIX.rstrip(".").replace(".", "/")).splitlines())
    installed = {n for n, r in records.items() if str(path_of(r["target"])) in files}
    chosen = choose(records, installed, previous or last["modules"], excluded, size)
    # Bisect an unlocalized failed batch whenever its entire outstanding set
    # would otherwise be retried together. Prefixes preserve dependency order.
    for failed in failures:
        if failed.isdisjoint(installed) and failed <= set(chosen):
            members = [i for i, n in enumerate(chosen) if n in failed]
            chosen = chosen[:members[(len(members) + 1) // 2]]
    content = {}
    for n in chosen:
        target = records[n]["target"]
        service.require(target == destination(n), f"unexpected target for {n}")
        path = path_of(target)
        data = (full / "provider" / path).read_bytes()
        service.require(digest(data) == receipt["targets"][target], f"verified provider changed: {n}")
        service.require(digest((service.POOL / path_of(n)).read_bytes()) == receipt["sources"][n]
                        == records[n]["sha256"], f"source changed: {n}")
        content[path] = data
    clients = clients_for(records, chosen, plan["summary"]["unchanged_client"])
    return chosen, clients, content, len(records) - len(installed)


def refill(service):
    config = service.ROOT / "continuous.json"
    if not config.exists() or not service.read(config)["enabled"]:
        return
    with service.lock(service.ROOT / "refill.lock"):
        settings = service.read(config)
        if not settings["enabled"]:
            return
        # Recheck inside queue.lock to avoid racing a manual submission or a second timer.
        with service.lock(service.ROOT / "queue.lock"):
            head = service.commit("HEAD")
            base, previous = head, None
            excluded, failures, live = set(), [], []
            for path in service.QUEUE.glob("*/spec.json"):
                batch = path.parent
                if (batch / "done.json").is_file():
                    continue
                spec = service.read(path)
                if not (batch / "blocked.json").is_file():
                    live.append((batch, spec))
                    continue
                blocked = service.read(batch / "blocked.json")
                if blocked["reason"] in ("base superseded", "prerequisite superseded"):
                    continue
                if blocked.get("stage") in ("full", "ledger") and spec["base"] == head:
                    service.save(service.ROOT / "feed.json", dict(state="needs repair", batch=batch.name,
                                                                 reason=blocked["reason"], log=blocked.get("log")))
                    return
                failed = set(spec["modules"])
                if not spec.get("automatic") or len(failed) == 1:
                    excluded.update(failed)
                else:
                    failures.append(failed)
            if live:
                if len(live) != 1:
                    return
                parent, spec = live[0]
                if spec["base"] != head or not (parent / "attempt.json").is_file():
                    return
                # Keep exactly one dependent candidate ready while Slurm checks its parent.
                base, previous = spec["candidate"], spec["modules"]
            chosen, clients, content, pending = prepare(service, base, settings["size"], excluded,
                                                        failures, previous)
            if not chosen:
                if live:
                    return
                state = "complete" if not pending else "needs repair"
                summary = dict(state=state, base=base, pending=pending, excluded=sorted(excluded))
                feed = service.ROOT / "feed.json"
                if not feed.exists() or service.read(feed) != summary:
                    service.save(feed, summary)
                return
            topic = chosen[0].split("OAI.", 1)[-1].rsplit(".", 1)[0]
            sha = make_commit(service.LIB, base, content, f"Integrate {len(chosen)} verified NS modules around {topic}")
            service.register(sha, base, sorted(chosen), clients, automatic=True)
            service.save(service.ROOT / "feed.json", dict(state="queued", batch=sha, modules=len(chosen),
                                                          pending_before=pending, base=base, topic=topic))
            print("prepared", sha, len(chosen), flush=True)
