/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.FilteredDerivedTotal
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.AssociatedDerivedPages
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.SpectralSequence
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Truncation
public import ReasLib.CategoryTheory.Functor.Derived.SpectralSequence
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Stupid
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison
public import ReasLib.CategoryTheory.Homology.SpectralSequence.FromPage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Alternative Filtration Realizations for Cartan--Eilenberg Spectral Sequences

This owner leaf contains the chosen stupid-filtration and canonical-truncation realizations.
Their comparison objects are organized in the sibling `First` and `Second` leaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂
open DerivedCategory.TStructure

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CochainComplex.CartanEilenbergResolution.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} B]
variable {E : Type u₃} [Category.{v₃} E]

namespace Stupid

variable [HasInjectiveResolutions A]

end Stupid

namespace Truncation

variable [HasInjectiveResolutions A]

end Truncation

end CochainComplex.CartanEilenbergResolution.SpectralSequence
