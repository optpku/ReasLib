/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.Exact
import StacksCheckRecall

/-!
# Lemma 77.7.5

In Situation 77.7.1, an exact sequence `ℱ ⟶ 𝒢 ⟶ ℋ ⟶ 0` of quasi-coherent modules
identifies the isomorphism functor of `v` with the vanishing functor of `u`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

/- Lemma 77.7.5: In Situation 77.7.1, given an exact sequence `ℱ ⟶ 𝒢 ⟶ ℋ ⟶ 0` of
quasi-coherent modules on `X`, the subterminal functors satisfy `F_{v,iso} = F_{u,zero}`:
for every scheme `T` over `B`, `baseChangeMap f T.hom v` is an isomorphism if and only if
`baseChangeMap f T.hom u` is zero. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
