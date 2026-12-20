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
# Homological Functors out of Verdier Quotients

The canonical factor is concrete data built by the strict localization construction.  Its
homologicality and the source-facing uniqueness statement are kept as separate Prop-valued API.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty
open scoped CategoryTheory.ObjectProperty

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty.VerdierQuotient.Homological

variable {D : Type u₁} [Category.{v₁} D] [Limits.HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] (P : ObjectProperty D)
  {A : Type u₂} [Category.{v₂} A] [Abelian A]

/-- Stacks 05RJ: the canonical homological factor through the Verdier quotient, given the
inversion witness required by the localization construction. -/
@[stacks 05RJ "canonical homological Verdier factor"]
noncomputable abbrev factor (H : D ⥤ A) [H.IsHomological]
    (h_inverts : P.trW.IsInvertedBy H) : D / P ⥤ A :=
  Localization.Construction.lift H h_inverts

namespace factor

/-- The canonical comparison from the composite of the quotient functor and the homological
factor to the original functor. -/
@[stacks 05RJ "comparison for the homological Verdier factor"]
noncomputable abbrev facIso (H : D ⥤ A) [H.IsHomological]
    (h_inverts : P.trW.IsInvertedBy H) :
    P.trW.Q ⋙ factor P H h_inverts ≅ H :=
  Localization.Lifting.iso P.trW.Q P.trW H (factor P H h_inverts)

section

variable [IsTriangulated D] [P.IsTriangulated]

end

end factor

section

variable [IsTriangulated D] [P.IsTriangulated]

end

end CategoryTheory.ObjectProperty.VerdierQuotient.Homological
