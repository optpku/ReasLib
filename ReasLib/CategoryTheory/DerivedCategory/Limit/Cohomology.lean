/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Compatibility
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.Cohomology

@[expose] public section

/-!
# Legacy Cohomology API for Sequential Derived Limits

The canonical short exact sequence is owned by `HomotopyLimit.IsOf.cohomologyShortExact`.
This leaf retains the total-derived-functor cohomology object, which is genuinely specific to
derived categories, and the historical `IsDerivedLimit` form of the short exact sequence.
@stack 07KY
@stack 08U5
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory

namespace DerivedLimit

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory C]
variable [HasDerivedCategory (SequentialInverseSystem C)]
variable [IsGrothendieckAbelian.{w} (SequentialInverseSystem C)]
variable [HasLimitsOfShape ℕᵒᵖ C]

end

end DerivedLimit

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasLimitsOfShape ℕᵒᵖ C]

namespace IsDerivedLimit

end IsDerivedLimit

end CategoryTheory
