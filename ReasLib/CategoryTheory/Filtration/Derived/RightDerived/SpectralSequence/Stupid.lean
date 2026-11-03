/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Stupid
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence

/-!
# Stupid-filtration spectral sequences for unbounded right-derived functors

The stupid filtration of a cochain complex produces the first hypercohomology spectral sequence.
This file records the construction for an arbitrary unbounded right-derived functor; geometric
global-sections statements are thin specializations of this owner.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe w wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Stupid

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F] [HasInjectiveResolutions A]

namespace Realization

end Realization

end CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Stupid
