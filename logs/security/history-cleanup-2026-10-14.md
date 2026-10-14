# Repository history cleanup — 2026-10-14

Both repository branches were rewritten to remove transport-provider identities and endpoint addresses from historical documentation and experiment metadata. Thirteen existing commits were inspected; nine file paths required redaction. No tags or pull-request refs were advertised by the remote during inspection.

All Lean source blobs and all accounting-log blobs were identical across the original and rewritten commits. File inventories were preserved. Token counters, item results, compiler evidence and source-file digests were retained. Current documentation points to the equivalent sanitized acceptance commit, `63f46bf6bfbc403c800e1faa5a1839b23e7cb774`.

Pattern checks found no private keys, GitHub access tokens, common API-key strings, populated credential assignments, bearer credentials, or credential-bearing URLs in the scanned history. This is a bounded scan, not a certification that every possible secret format is absent. Official model-pricing documentation and mathematical source URLs remain as evidence.

Existing clones must adopt the rewritten history before pushing. Merging an old branch can restore removed content. GitHub may retain unreachable commits or cached views after a force update; only GitHub can purge those server-side copies. Other people's clones are outside this cleanup's control.
