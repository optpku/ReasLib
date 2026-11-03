/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Cap.OpenRestriction

/-!
# Open restriction of the fibre-cycle action on cycles

The fibre-cycle action commutes with restriction to compatible open subschemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.CyclesOnFibers

variable {S X Y : Scheme.{u}} [UniversallyCatenary S]
    (p : Y ⟶ S) (f : X ⟶ Y)
    [LocallyOfFiniteType p] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (r : ℕ) (e : ℤ)

/- Lemma 62.11.2: If `U ⊆ X` and `V ⊆ Y` are open and `f(U) ⊆ V`, then
`(α ∩ β)|_U` equals `α|_U ∩ β|_V`. -/

end AlgebraicGeometry.Scheme.Hom.CyclesOnFibers
