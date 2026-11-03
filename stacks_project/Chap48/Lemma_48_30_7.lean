/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Triangulated
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

universe v

/- Lemma 48.30.7: let `j : U ⟶ X` be an open immersion of Noetherian schemes and let `T`
be a positive inverse system of distinguished triangles `Kₙ ⟶ Lₙ ⟶ Mₙ ⟶ Kₙ[1]` in
`Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf]`. If the pro-objects presented by `(Kₙ)` and
`(Mₙ)` are isomorphic to those of Deligne systems for `j`, then the pro-object presented by
`(Lₙ)` is also isomorphic to that of a Deligne system for `j`. -/

