/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.Complex

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived.Limit.Complex

/- Lemma 20.38.2 (08BY): let `(F_n^•)` be an inverse system of complexes of `𝒪_X`-modules and
let `𝓑` be a basis of opens. If the degree towers in degrees `m - 2` and `m - 1`, and the
cohomology tower in degree `m - 1`, have vanishing `R¹ lim` on `𝓑`, while the degree-`m`
cohomology tower is constant after `n₀`, then both canonical maps
`H^m(lim F) ⟶ lim H^m(F) ⟶ H^m(F_{n₀})` are isomorphisms. -/

end
