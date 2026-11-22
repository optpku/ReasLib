---
name: reaslib-search
description: Find ReasLib Lean 4 declarations from mathematical descriptions or proof goals. Use when looking for a ReasLib definition, theorem, import path, or source through the ReasAtlas search API.
---

# ReasLib Search

Search semantically first. Describe the mathematical setting, relevant hypotheses,
and the conclusion or proof step you need in the query itself. Start with 10
hits per query and compare their Lean types with the goal.

```sh
curl --fail-with-body --silent --show-error --max-time 30 \
  https://atlas.reaslab.io/api/v1/search/reaslib/search \
  -H 'Content-Type: application/json' \
  --data '{
    "query": ["For a composite objective in two blocks, how does the second proximal gradient update use the updated first block?"],
    "num_results": 10,
    "mode": "semantic"
  }'
```

The response contains one ranked array per input query. In each hit's `result`,
join `name` with dots for the Lean declaration and `module_name` with dots for
the import. Use `type` to check hypotheses and `doc_url` to retrieve Lean
source. When working on a proof, confirm the declaration in the project's pinned
ReasLib revision, for example with an import and `#check`.

If semantic results miss a known identifier or exact phrase, send that string
with `"mode": "keyword"`. For a generic mathematical goal, refine the hypotheses
or conclusion and keep semantic mode.
