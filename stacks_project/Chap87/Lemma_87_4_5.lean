/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.LinearTopology.Completion
import StacksCheckRecall

/-!
# Lemma 87.4.5

Exactness of the completed sequence along a submodule of a linearly topologized
module with a countable neighbourhood basis of `0`, identification of the
completed submodule with the closure of its image, and openness of the completed
quotient map.
-/

@[expose] public section

universe u v

open scoped Topology

/- Lemma 87.4.5 (1): If `R` is a topological ring, `M` is a linearly topologized
`R`-module with a countable fundamental system of neighbourhoods of `0`, and `N`
is a submodule of `M`, then
`0 → Completion R N → Completion R M → Completion R (M ⧸ N) → 0` is exact. -/

/- Lemma 87.4.5 (2): If `R` is a topological ring, `M` is a linearly topologized
`R`-module, and `N` is a submodule of `M`, then `Completion R N` is the closure
of the image of `N → Completion R M`. -/

/- Lemma 87.4.5 (3): If `R` is a topological ring, `M` is a linearly topologized
`R`-module with a countable fundamental system of neighbourhoods of `0`, and `N`
is a submodule of `M`, then `Completion.map_mkQ N : Completion R M → Completion R (M ⧸ N)`
is open. -/

