/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

/- Lemma 48.30.9: let `j : U ⟶ X` be an open immersion of Noetherian schemes, let
`a ≤ b`, and let `K` be a positive inverse system in
`Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf]` whose cohomology vanishes outside `[a, b]`.
Then the pro-object presented by `K` is isomorphic to that of a Deligne system if and only if,
for one fixed ideal `I` cutting out `X \ U` and every `p : ℤ`, there is a coherent module `F`
such that the degree-`p` cohomology system of `K` and the positive system `(I ^ n F)` present
isomorphic pro-objects. The same fixed ideal `I` is used in every degree. -/

