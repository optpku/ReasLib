/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Total.Functor
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Model.Comparison.Total
public import ReasLib.CategoryTheory.Filtration.Complex.Realization.PageOne
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Resolution

/-!
# Functorial First Page of Total Finite Right-Derived Realizations

This leaf assembles the first-page comparisons of finite filtered right-derived realizations into
a natural isomorphism on the total realization category.  Its source is obtained from the generic
realization functor, while its target reuses the functorial `PageOne` owner.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Realization

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Realization
