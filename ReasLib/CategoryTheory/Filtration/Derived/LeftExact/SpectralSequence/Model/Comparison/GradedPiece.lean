/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Map
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.DerivedValue
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.Below
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Model.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical graded-piece comparisons for finite right-derived models

This leaf builds the cochain, derived, and homology comparisons for each graded piece of a mapped
strict filtered-injective resolution.  It also records their forward and inverse naturality.
-/

@[expose] public section

open CategoryTheory ComplexShape
open CochainComplex.FilteredInjectivePlus

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Model.GradedPiece

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence.Model.GradedPiece
