---
name: reaslib-search
description: Find ReasLib Lean 4 declarations from mathematical statements or proof goals. Use when looking for a ReasLib definition, theorem, import path, or source through the ReasAtlas search API.
---

# ReasLib Search

Use semantic search to find a Lean declaration from a mathematical statement.
State the hypotheses and conclusion, including the quantity and rate for a
convergence result. A short topic phrase works for initial discovery.

From the repository root, run the bundled [Python client](scripts/query.py).
This example searches for the geometric distance bound for gradient descent.

```sh
python3 .agents/skills/reaslib-search/scripts/query.py \
  'For an m-strongly convex, L-smooth function on a real Hilbert space with m, L > 0 and minimizer x*, gradient descent with fixed step size 0 < a <= 2/(m + L) satisfies ||x_k - x*||^2 <= (1 - 2*a*m*L/(m + L))^k * ||x_0 - x*||^2 for every k.'
```

The JSON response has one ranked array per input query. In each hit's
`result`, join `module_name` and `name` separately with dots to obtain the
Lean import path and declaration name. Compare `type` with the statement
and open `doc_url` for the indexed source. For example, check
`is_l_smooth_on.strongConvex_gradient_descent_rates` after importing
`ReasLib.Optimization.Algorithms.GradientDescent.StrongConvex` in the
project's pinned ReasLib revision.

For a known Lean identifier or a distinctive phrase, use `--mode keyword`.
Use `--limit` to set the maximum number of hits per query (default 10).
