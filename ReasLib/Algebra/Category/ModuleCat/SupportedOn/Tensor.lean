/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedAction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Derived
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Derived tensor products and sections with support

This module re-exports the derived tensor product and the regular module action for modules over
commutative rings, together with derived sections supported on subsets of the prime spectrum.
It also makes available Krull dimension and the full subcategory of derived objects whose
cohomology satisfies a given object property in every degree.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory
open DerivedCategory.DerivedTensor
open DerivedCategory.DerivedTensor.Bifunctor.Right
open DerivedCategory.DerivedTensor.Right

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

namespace DerivedSections

end DerivedSections

end CategoryTheory.ModuleCat.SupportedOn
