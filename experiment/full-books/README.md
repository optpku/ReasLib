# Original three books: full-coverage incremental integration

This run extends the existing ReasLib baseline; the Nesterov, Sun–Yuan and May pilots have not been started.

| Source | Files | Declarations | Previous accepted items | Additional prior decisions | Pending declarations |
| --- | ---: | ---: | ---: | ---: | ---: |
| Lebl | 57 | 1,204 | 100 | 139 | 965 |
| Beck | 875 | 7,472 | 100 | 370 | 7,002 |
| Tao | 100 | 2,361 | 100 | 115 | 2,146 |

Declaration counts include definitions, helper lemmas, instances and inductive types. They are not counts of new public theorems. Prior decisions are reused as evidence, not independently counted as accepted items.

## Execution

1. Preserve the previous 300 accepted items and their evidence.
2. Use `file-plan.json` to process source files in dependency order, retaining chapter labels. Independent books can run concurrently.
3. The first batch has six files covering 151 pending declarations. Compile source files before integration.
4. Include incomplete proofs in the same task inventory and workflow; do not discard them to improve success rates.
5. Check source recovery for both reused and newly integrated declarations. Frozen contracts record the original source specifications. Compile recovery certificates and review their assumptions and conclusions against these contracts.
6. Run strict manifest/proof validation, affected consumers and dependency regressions before accepting a batch into the existing public library. Preserve compatibility with the previous 300 items.
7. Start the next dependency frontier after recovery and regression checks pass. Do not silently bypass a failed prerequisite.

## Coverage boundary

The inventory covers declarations recognized in the fixed existing formalization projects. Original textbook-to-source completeness still requires chapter-by-chapter comparison. Missing textbook content should be added to the same inventory and integration workflow when identified. A textual scan found no placeholder proofs in this source snapshot; this does not establish compilation or semantic correctness of every file.

## Records

- `summary.json`: source baseline and counts.
- `inventory.json`: source identities, declaration headers, reuse status and recovery status.
- `files.json` and `file-plan.json`: source hashes, chapters and dependencies.
- `contracts/`: immutable first-batch source specifications.
- `recovery/`: generated certificates and mappings, subject to independent validation.
- `../../logs/experiments/2026-10-14-full-books/`: response-level usage and estimated cost records.

The original M2F implementation is reused without code changes for this run. Preparation and recovery checks are performed outside M2F. The independent Lebl construction is separate from this batch.
