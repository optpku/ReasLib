# Experiment accounting log / 实验用量日志

Snapshot: 2026-10-14. This directory preserves accounting separately from the repository presentation. It contains no prompts, credentials, endpoint addresses, or transport-provider identities.

| File | Purpose |
|---|---|
| `responses.jsonl` | 27,270 deduplicated response records: hashed event ID, UTC timestamp, item ID, model, model-evidence basis, scope, and token counters |
| `item-tokens.json` | Token totals for each of the 300 selected items |
| `coverage.json` | Missing-usage coverage, session counts, and model-verification evidence |
| `pricing.json` | Official reference prices, peak-hour rules, source links, and checked dates |
| `official-cost-summary.json` | Recomputed totals by batch, pricing period, and book |
| `reprice.py` | Reproduce the cost summary using only the files in this directory |

Run `python3 reprice.py` from this directory to regenerate the summary. It uses Python's standard library and decimal arithmetic. It rejects duplicate events and dates outside the checked calendar rather than guessing their price period.

## Recorded usage

| Scope | Responses | Input | Cached input (subset) | Output | Total |
|---|---:|---:|---:|---:|---:|
| Three-book batch (`batch300`) | 26,671 | 1,453,159,836 | 1,368,152,064 | 29,676,778 | 1,482,836,614 |
| Earlier four-item pilot (`other`) | 599 | 28,385,796 | 26,656,768 | 689,412 | 29,075,208 |

Input includes cached input. Output includes reasoning tokens. The three-book batch contains 20,769,602 reasoning output tokens; the pilot contains 493,339. Neither subset is charged twice. Recorded failures, retries and repairs are included; the independent Lebl task and external coordination costs are excluded.

## Official reference pricing

Source: [DeepSeek Models & Pricing](https://api-docs.deepseek.com/quick_start/pricing/), checked 2026-10-14. DeepSeek V4 Pro corresponds to `DeepSeek-V4-Pro-0813` on the official price page.

| USD per million tokens | Non-cached input | Cached input | Output |
|---|---:|---:|---:|
| Pro, off-peak | 0.66 | 0.022 | 1.98 |
| Pro, peak | 1.32 | 0.044 | 3.96 |

Peak periods are 01:00–04:00 and 06:00–10:00 UTC on weekdays excluding Chinese public holidays. All recorded events fall on October 12–14, 2026, outside the National Day holiday in the [official calendar](https://www.gov.cn/zhengce/zhengceku/202511/content_7047091.htm). The end of each interval is exclusive.

Cost = `((input − cached_input) × input_rate + cached_input × cached_rate + output × output_rate) / 1,000,000`.

Using recorded response timestamps gives **$236.569063940** for the three-book batch and **$5.280683936** for the earlier pilot, totaling **$241.849747876**. This replaces the previous flat-price estimate; the token counts have not changed. These are reference-price estimates, not actual charged amounts. A response timestamp may differ from the provider's billing timestamp, especially across a peak boundary; the records do not establish that the requests were billed directly by the model developer.

## Evidence gaps

- 307 historical sessions have no usage records, all dated 2026-10-13 UTC. Missing usage is not treated as zero cost.
- In the three-book batch, 23,620 responses have model confirmation by upstream response ID and 1,364 by a unique usage/time match. Another 1,687 use the requested model as an assumption.
- Recorded and assumed models are Pro. There are no verified Flash responses to price. An unverified fallback is not silently assigned the price of the current Flash model.
- `model_basis` in the response log preserves the distinction between observed and assumed models. Upstream verification labels describe evidence, not transport-provider identities.
- Provider identities and endpoint addresses have been scrubbed from both current files and rewritten branch history. Token counters remain unchanged; see ../../security/history-cleanup-2026-10-14.md.

## 中文说明

逐响应输入、缓存输入、输出、推理输出和总 token 均已保留，可据此重新核算。估算采用模型官方价格与记录时间对应的峰谷时段，不沿用中间服务的单价。历史用量缺失、实际模型未核实及计费时间差异均保留说明，不能将该估算当作完整账单。
