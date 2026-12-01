"""Check both NS build receipts against a candidate tree and render the release ledger."""
from datetime import date
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from ns_merge import EXISTING, NATIVE_TOPICS, OAI, SCOPE, path_of
from ns_service import require


def render(lib, pool, ledger, request, run, previous):
    tree = Path.cwd()
    spec = json.loads(request.read_bytes())
    full = json.loads((run / "full/verified.json").read_bytes())
    local = json.loads((run / "local/verified.json").read_bytes())
    records = json.loads((run / "full/plan.json").read_bytes())["modules"]

    def files_at(rev):
        return set(subprocess.check_output(["git", "ls-tree", "-r", "--name-only", rev, "--", "ReasLib"],
                                           cwd=tree, text=True).splitlines())

    def check(path, expected):
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected, f"receipt differs: {path}")

    history = sorted(request.parent.parent.glob("*/done.json"),
                     key=lambda p: p.stat().st_mtime_ns, reverse=True)
    for path in history:
        release = json.loads(path.read_bytes())
        if subprocess.run(["git", "merge-base", "--is-ancestor", release["candidate"], spec["base"]],
                          cwd=tree).returncode:
            continue
        prior = json.loads((Path(release["run"]) / "full/verified.json").read_bytes())
        for field in ("sources", "targets", "aliases"):
            missing = set(prior[field]) - set(full[field])
            require(not missing, f"previously verified {field} missing: {sorted(missing)}")
        break

    files = files_at(spec["candidate"])
    old = files_at(spec["base"])
    installed = {n for n, r in records.items() if str(path_of(r["target"])) in files}
    before = {n for n, r in records.items() if str(path_of(r["target"])) in old}
    added = installed - before
    require(before <= installed and set(spec["modules"]) <= installed and added, "unexpected migration delta")
    require({records[n]["target"] for n in added} <= local["targets"].keys(), "added module outside scoped test")
    require(set(local["targets"]) <= {records[n]["target"] for n in installed}, "missing selected dependency")
    require({r["target"] for r in records.values()} == full["targets"].keys(), "partial full receipt")
    require(full["consumer_targets"] == ["NavierStokes", "NSMergeSupport", "NSMergeClient"], "consumer coverage")
    require(local["additional_clients"] == spec["clients"], "client coverage")
    require(set(records) == full["sources"].keys(), "source coverage")
    for receipt in (local, full):
        require(receipt["head"] == spec["candidate"] and receipt["job"] == os.environ["SLURM_JOB_ID"],
                "receipt belongs to another candidate or job")
        require(receipt["upstream"] == subprocess.check_output(
            ["git", "-C", pool / "upstream/openai", "rev-parse", "HEAD"], text=True).strip(), "upstream moved")
        for p, h in receipt["pins"].items():
            check(tree / p, h)
        for n, h in receipt["sources"].items():
            check(pool / path_of(n), h)
        for n, h in receipt["curated"].items():
            require(str(path_of(n)) in files, f"untracked math implementation: {n}")
            check(tree / path_of(n), h)
    for n in installed:
        target = records[n]["target"]
        check(tree / path_of(target), full["targets"][target])
        if target in local["targets"]:
            require(local["targets"][target] == full["targets"][target], f"scoped target differs: {n}")

    def short(n):
        return n.removeprefix(next((s for s in SCOPE if n.startswith(s)), OAI))

    def group(n):
        label = short(n)
        if n.startswith(SCOPE):
            return next(s for s in SCOPE if n.startswith(s)), label.partition(".")[0] if "." in label else "根目录"
        return OAI, ".".join(label.split(".")[:2])

    def link(label, path):
        return f"[{label}]({os.path.relpath(path, ledger.parent)})"

    @lru_cache(None)
    def dependencies(n):
        return frozenset(d for child in records[n]["dependencies"] for d in ({child} | dependencies(child)))

    source = lambda n: link(short(n), pool / path_of(n))
    names = EXISTING | {k: v[0] for k, v in NATIVE_TOPICS.items()}
    pending = set(records) - installed
    ready = {n for n in pending if dependencies(n) <= installed}
    ns = {n for n in records if n.startswith(SCOPE)}
    mathlib = next(p["rev"] for p in json.loads((tree / "lake-manifest.json").read_text())["packages"]
                   if p["name"] == "mathlib")
    checks = re.findall(r"(\d+) original types, (\d+) original definitions verified",
                        (run / "full.log").read_text())
    types = sum(int(t) for t, _ in checks)
    defs = sum(int(d) for _, d in checks)
    require(types == len(full["aliases"]), "declaration count differs")
    previous_file = ledger.with_name("NS-迁移清单-" + previous[:12] + ".md")
    lines = ["# NS 模块迁移清单", "",
             f"{date.today()} 核验。ReasLib 分支 `lean-4.35` 的提交为 `{spec['candidate'][:12]}`，"
             f"工具链为 `{(tree / 'lean-toolchain').read_text().strip()}`，Mathlib 为 `{mathlib[:12]}`。", "",
             "已迁入条目的主库入口与全量构建回执逐文件核对。欠缺前置统计所有尚待迁入的传递依赖，每项只计一次。", "",
             "| 范围 | 已迁入（本批新增） | 未迁入 | 本轮编译覆盖 |", "| --- | ---: | ---: | ---: |"]
    for label, members in (("NS 本体", ns), ("支撑模块", set(records) - ns), ("合计", set(records))):
        lines.append(f"| {label} | {len(installed & members)}（+{len(added & members)}） | "
                     f"{len(pending & members)} | {len(members)}/{len(members)} |")
    lines += ["", f"前置均已迁入的候选共 {len(ready)} 个，其中 NS 本体 {len(ready & ns)} 个，支撑模块 {len(ready - ns)} 个。",
              "", "## 本批收录", ""]
    for n in sorted(added):
        target = names.get(short(n), records[n]["target"])
        lines.append(f"- {source(n)} → {link(target, lib / path_of(target))}")
    lines += ["", "指定的原样调用方为 " + ("、".join(source(n) for n in spec["clients"]) or "无") + "。",
              "", f"作业 `{full['job']}` 完成局部、全量双端以及同一提交的主库整库构建。"
              f"全量审计核对 {types} 个旧声明类型和 {defs} 个定义体。"
              + "、".join(link(label, run / (stage + ".log")) for label, stage in
                         (("局部与调用方", "local"), ("全量与旧入口", "full"), ("主库整库", "host"))) + "。",
              "", link("上一版清单与历次迁移记录", previous_file), ""]
    partial = {"MathematicalPhysics.NavierStokes.Material.Scales", "MathematicalPhysics.RapidForcing.ScaleBounds",
               "MathematicalPhysics.AlternatingFlow.Scales"}
    for title, members in (("NS 本体", ns), ("支撑模块", set(records)-ns)):
        lines += ["## " + title, ""]
        for prefix, g in sorted({group(n) for n in members}):
            rows = sorted(n for n in members if group(n) == (prefix, g))
            lines += [f"### {g}（已迁入 {len(installed.intersection(rows))}/{len(rows)}）", "",
                      f"来源模块名以 `{prefix}` 开头。", "",
                      "| 来源模块 | 迁移状态 | 欠缺前置 | 主库入口或已有复用 |", "| --- | --- | ---: | --- |"]
            for n in rows:
                status, info = "未迁入", "—"
                if n in installed:
                    status = "已迁入（本批）" if n in added else "已迁入（此前）"
                    info = link("主库入口", lib / path_of(records[n]["target"]))
                    if short(n) in names:
                        info += " · " + link("数学实现", lib / path_of(names[short(n)]))
                elif n.removeprefix(OAI) in partial:
                    info = link("几何级数公共定理已入库", lib / path_of("ReasLib.Analysis.SpecificLimits.GeometricSeries"))
                elif n == SCOPE[1] + "BalancedTransport.EffectiveArithmetic":
                    info = link("候选复用的整数定理", lib / path_of("ReasLib.Computability.Primrec.Int"))
                lines.append(f"| {source(n)} | {status} | {len(dependencies(n)-installed)} | {info} |")
            lines.append("")
    (run / "ledger.md").write_text("\n".join(lines))
    print(f"{len(installed)} installed, {len(pending)} pending, {len(records)} compiled")


if __name__ == "__main__":
    render(*(Path(x) for x in sys.argv[1:-1]), sys.argv[-1])
