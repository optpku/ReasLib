/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.LinearTopology.AdicCompletion
import StacksCheckRecall

/-!
# Lemma 87.4.6

If a linearly topologized module has an open `I`-adic submodule for a finitely
generated ideal `I`, then its inverse-limit completion does as well, and the
canonical maps `M → Completion R M ⧸ I ^ n • ⊤` identify
`Completion R M ⧸ I ^ n • ⊤` with `M ⧸ I ^ n • ⊤` for `n ≥ 1`.
-/

@[expose] public section

universe u v

open scoped Topology

namespace IsLinearTopology.Completion

/- Lemma 87.4.6 (1): if `R` is a topological ring, `M` is a topological `R`-module,
and `I` is a finitely generated ideal such that `N` is an open `I`-adic submodule of
`M`, then `LinearMap.range (map_subtype N)` is an open `I`-adic submodule of
`Completion R M`. -/

/- Lemma 87.4.6 (2): if `R` is a topological ring, `M` is a topological `R`-module,
and `I` is a finitely generated ideal such that `N` is an open `I`-adic submodule of
`M`, then for every `n ≥ 1` the canonical map
`(I ^ n • ⊤).mkQ ∘ₗ of : M →ₗ[R] Completion R M ⧸ I ^ n • ⊤` has kernel
`I ^ n • ⊤` and is surjective. -/

/- The inverse-limit completion of an open `I`-adic submodule is `I`-adic. -/

end IsLinearTopology.Completion
