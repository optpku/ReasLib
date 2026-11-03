/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.OpenRestriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

universe u

/- Remark 48.32.7: in Situation 48.16.1, for an open immersion `i : U ⟶ X` and
`f : X ⟶ Y`, the restriction transformation `Rg_! (K|_U) ⟶ Rf_! K`, natural in
`K`, obtained from represented Hom agrees both with the construction through
`Rf_! ∘ Ri_!` and with the construction using any fixed compactification. -/

