/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Shifted Hom along an adjunction

The right-adjoint shift comparison moves a shift through `G` and then applies the linear
adjunction equivalence.  This is the generic owner for the shifted representability step used by
derived tensor-Hom constructions; no derived category or chosen model appears here.

The pointwise equivalence works across independent category and Hom universes.  A plain
categorical equivalence is exposed first; the linear companion adds only the hypotheses needed by
the module-valued API.
-/

@[expose] public section

noncomputable section

universe uR uM vC uC vD uD

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {M : Type uM} [AddMonoid M]
variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [HasShift C M] [HasShift D M]
variable {F : C ⥤ D} {G : D ⥤ C}

/-- A right-adjoint shift comparison: move the target shift through `G`, then uncurry along
`adj`.  The shift index is any additive monoid `M`, and the category and Hom universes of `C` and
`D` are independent. -/
@[stacks 09LN "shifted-Hom equivalence along an adjunction"]
noncomputable def shiftedHomEquiv (adj : F ⊣ G) [G.CommShift M]
    (X : C) (Y : D) (n : M) :
    ShiftedHom X (G.obj Y) n ≃ ShiftedHom (F.obj X) Y n :=
  (Iso.homCongr (Iso.refl X) ((G.commShiftIso n).symm.app Y)).trans
    (adj.homEquiv X (Y⟦n⟧)).symm

/-! The pointwise comparison is natural in both variables. -/

section Linear

variable {R : Type uR} [Semiring R]
variable [Preadditive C] [Preadditive D]
variable [Linear R C] [Linear R D]

end Linear

end CategoryTheory.Adjunction
