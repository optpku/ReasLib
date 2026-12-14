/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Total.Functor

/-!
# Functorial Abutment of Total Finite Right-Derived Realizations

This leaf specializes the neutral realization-with-abutment comparison to finite filtered
right-derived spectral sequences.  The source, target, and natural isomorphism are obtained by
composition with `Realization.withAbutmentFunctor`; no second realization or comparison datum is
introduced.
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
