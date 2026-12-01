"""Reuse compiled facets for newly added host modules, then let Lake check its traces."""
from pathlib import Path
import fcntl
import hashlib
import json
import os
import shutil
import subprocess
import tempfile


def seed(cache, host_build, snapshot, base, candidate, verified):
    receipt = json.loads((verified / "verified.json").read_bytes())
    if receipt["head"] != candidate or receipt["job"] != os.environ["SLURM_JOB_ID"]:
        raise ValueError("cache receipt belongs to a different build")
    paths = subprocess.check_output(["git", "diff", "--name-only", "--diff-filter=A", base, candidate,
                                     "--", "ReasLib"], cwd=snapshot, text=True).splitlines()
    eligible = receipt["curated"] | receipt["targets"]
    count = 0
    with (cache / "writer.lock").open("a") as stream:
        fcntl.flock(stream, fcntl.LOCK_SH)
        for filename in paths:
            path = Path(filename)
            if path.suffix != ".lean":
                continue
            stem = path.with_suffix("")
            expected = eligible.get(".".join(stem.parts))
            if expected is None:
                continue
            for source in (snapshot / path, verified / "provider" / path):
                if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
                    raise ValueError(f"source differs from cache receipt: {source}")
            roots = [Path(d) / stem.parent for d in ("lib/lean", "ir")]
            cache_build = cache / "provider"
            facets = [p.relative_to(cache_build) for root in roots
                      for p in (cache_build / root).glob(stem.name + ".*")
                      if p.is_file() and not p.name.endswith(".setup.json")]
            trace = roots[0] / (stem.name + ".trace")
            if trace not in facets or any((host_build / p).exists() for p in facets):
                continue
            if json.loads((cache_build / trace).read_bytes()).get("synthetic", True):
                continue
            for artifact in sorted(facets, key=lambda p: p == trace):
                target = host_build / artifact
                target.parent.mkdir(exist_ok=True, parents=True)
                with tempfile.NamedTemporaryFile(dir=target.parent) as temp:
                    with (cache_build / artifact).open("rb") as source:
                        shutil.copyfileobj(source, temp)
                    temp.flush()
                    os.link(temp.name, target)
            count += 1
    print(f"Seeded {count} new modules from verified Lake artifacts", flush=True)


if __name__ == "__main__":
    import sys
    cache, build, tree, base, candidate, verified = sys.argv[1:]
    seed(Path(cache), Path(build), Path(tree), base, candidate, Path(verified))
