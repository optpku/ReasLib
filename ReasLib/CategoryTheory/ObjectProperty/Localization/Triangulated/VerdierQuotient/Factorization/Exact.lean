/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Kernel
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exact Functors out of Verdier Quotients

This leaf exposes the canonical strict factor, its shift structure, exactness, and the morphism
computation needed by downstream applications.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty
open scoped CategoryTheory.ObjectProperty

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty.VerdierQuotient.Exact

variable {D : Type u₁} [Category.{v₁} D] [Limits.HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (P : ObjectProperty D)
  {E : Type u₂} [Category.{v₂} E] [Limits.HasZeroObject E]
  [HasShift E ℤ] [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated E]

/-- Stacks 05RJ: the canonical exact factor through the Verdier quotient, given the inversion
witness required by the localization construction. -/
@[stacks 05RJ "canonical exact Verdier factor"]
noncomputable abbrev factor (F : D ⥤ E) [F.CommShift ℤ] [F.IsTriangulated]
    (h_inverts : P.trW.IsInvertedBy F) : D / P ⥤ E :=
  Localization.Construction.lift F h_inverts

namespace factor

/-- The canonical comparison from the composite of the quotient functor and the exact factor
to the original functor. -/
@[stacks 05RJ "comparison for the exact Verdier factor"]
noncomputable abbrev facIso (F : D ⥤ E) [F.CommShift ℤ] [F.IsTriangulated]
    (h_inverts : P.trW.IsInvertedBy F) :
    P.trW.Q ⋙ factor P F h_inverts ≅ F :=
  Localization.Lifting.iso P.trW.Q P.trW F (factor P F h_inverts)

section

variable [IsTriangulated D] [P.IsTriangulated]

/-- The canonical exact factor carries the shift comparison induced by localization. -/
@[stacks 05RJ "shift structure on the canonical exact Verdier factor"]
noncomputable instance commShift (F : D ⥤ E) [F.CommShift ℤ]
    [F.IsTriangulated] (h_inverts : P.trW.IsInvertedBy F) :
    (factor P F h_inverts).CommShift ℤ :=
  Functor.commShiftOfLocalization P.trW.Q P.trW ℤ F (factor P F h_inverts)

end

end factor

section

variable [IsTriangulated D] [P.IsTriangulated]

end

end CategoryTheory.ObjectProperty.VerdierQuotient.Exact
