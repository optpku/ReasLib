"""Regenerate the three compact reports from authoritative JSON; no ledger mutation."""
from pathlib import Path
import json
R=Path(__file__).resolve().parents[3]; B=R/'experiment/optlib-merge'; D=B/'docs'
source=json.loads((D/'merge-list.json').read_text());mapping=json.loads((R/'docs/integration/optlib/source-map.json').read_text());mapped={e['id']:e for e in mapping['entries']};units=json.loads((D/'integration-units.json').read_text());stats=json.loads((D/'merge-statistics.json').read_text())
assert len(source['entries'])==len(mapped)==815 and len(units['units'])==439
assert all(e['status']=='merged'for e in source['entries'])
rows=['# Optlib 来源合并清单','','815项全部已合并：695条原结论、120项辅助声明；固定源提交 `5da27c5f95aa`。每项原陈述、处理决定、恢复及核验证据保留在[完整账本](docs/merge-list.json)。','','本表列出当前数学接口或组合资源，不要求每个来源新增一个公共名字；私有证明与定义处置详见[当前来源映射](../../docs/integration/optlib/source-map.json)。全局状态见[CURRENT_STATUS](CURRENT_STATUS.md)，归并统计见[MERGE_STATISTICS](MERGE_STATISTICS.md)。','']
last=None
for e in source['entries']:
 s=e['source'];path=s['path']
 if path!=last:
  rows+=['## '+path,'','| ID | 原声明 | 类型 | 当前数学接口 / 组合资源 |','| --- | --- | --- | --- |'];last=path
 m=mapped[e['id']];dest=m.get('current_mathematical_destination',{});targets=dest.get('formal_targets')or[]
 if dest.get('lexical_private_identity'):targets=[dest['lexical_private_identity']+'（正式私有证明）']
 if not targets:targets=e.get('canonical_target',{}).get('declarations')or e.get('target',{}).get('declarations')or[dest.get('disposition','见来源映射')]
 label=s.get('name_token')or e['id'];url=s.get('url')or'';name='['+label.replace('|','\\|')+']('+url+')'if url else label
 target='<br>'.join('`'+x.replace('|','\\|')+'`'for x in targets)
 rows.append('| '+e['id']+' | '+name+' | '+s['kind']+' | '+target+' |')
(B/'MERGE_LIST.md').write_text('\n'.join(rows)+'\n')
rows=['# 入库单元与依赖','','439个原整合单元已验收。单元数不等于定理数；同一来源可以拆为多个单元，多个来源也可复用同一接口。','','下表保留职责与依赖摘要；完整目标、审查问题及证据见[单元账本](docs/integration-units.json)。这是整合设计记录，不是可直接执行的Lean调度图。','','| 单元 | 数学职责 | 来源 | 陈述依赖 | 证明依赖 |','| --- | --- | --- | --- | --- |']
for u in units['units']:
 row=[u['id'],u.get('title',u['id']),', '.join(u['source_ids']),', '.join(u['statement_dependencies'])or'—',', '.join(u['proof_dependencies'])or'—']
 rows.append('| '+' | '.join(str(v).replace('|','\\|').replace('\n',' ')for v in row)+' |')
(B/'MERGE_UNITS.md').write_text('\n'.join(rows)+'\n')
i=stats['implementation'];baseline=stats['baseline']
(B/'MERGE_STATISTICS.md').write_text(f'''# 合库与归并统计

## 原来源覆盖

| 项目 | 数量 |
| --- | ---: |
| 原 theorem | {baseline['source_theorems']} |
| 原 lemma | {baseline['source_lemmas']} |
| 原结论合计 | 695 |
| 辅助声明 | 120 |
| 全部来源及已完成来源 | 815 / 815 |
| 已验收整合单元 | 439 / 439 |
| 保留的ADMM正式私有来源结论 | 168 |

## 原合库的公共接口归并口径

以下为原合库账本的统计，**不包括随后新增的数学理论，也不是当前整个ReasLib的定理总数**。

| 指标 | 数量 |
| --- | ---: |
| 不同公共来源接口 | {i['distinct_public_source_interfaces']} |
| 其中新增主接口 | {i['new_public_source_interfaces']} |
| 其中复用既有接口 | {i['existing_public_interfaces_reused']} |
| 多对一定理组 | {i['many_to_one_theorem_groups']} |
| 多对一定义复用组 | {i['many_to_one_definition_reuse_groups']} |
| 参与多对一的来源 | {i['sources_in_many_to_one_groups']} |
| 一对多组 / 多对多组 | {i['one_to_many_groups']} / {i['many_to_many_groups']} |

不能用“695减去公共接口数”计算删减比例：来源可能拆分、通过组合恢复，或以正式私有证明保留。每项结论的完整恢复义务一直保留。[完整统计](docs/merge-statistics.json)及[逐批归并依据](docs/merge-effects.json)可供核对。

## 后续打磨

| 批次 | 数学改进 | 当批串行检查 |
| --- | --- | ---: |
| 041 | PG平方根KL率暴露显式下降系数，恢复旧完整接口 | 57 |
| 043 | ADMM共享下降与势函数组件界；八段旧证明249→58行 | 60 |
| 044 | 局部平方根KL尾部率，BCD复用 | 76 |
| 045 | EReal次微分光滑扰动及非凸法锥临界条件 | 70 |
| 046 | 紧集统一平方根系数及紧轨道几何率 | 80项历史绑定＋4项注释后补验；已验收 |

检查次数按批记录，包含重复消费者，不应相加作为独立测试数量。编译器辅助声明与数学定理分开计数，详见各批JSON。最新验收状态只在[CURRENT_STATUS](CURRENT_STATUS.md)维护。
''')
