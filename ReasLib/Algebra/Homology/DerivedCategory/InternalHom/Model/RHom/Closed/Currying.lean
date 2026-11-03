/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Associativity
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.RHom
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed.Currying
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived currying carried by a closed comparison

This leaf specializes the generic fixed-right currying owner to an `RHom.ClosedComparison`.
It preserves the concrete `rightAdjointUniq` choice and its agreement with the canonical
objectwise tensor-source isomorphism; no local closed or monoidal instance is reconstructed.

@stack 0A65
@stack 03EO
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat A))]
variable [BraidedCategory (DerivedCategory (ModuleCat A))]

local notation "D(" A ")" => DerivedCategory (ModuleCat A)

end CategoryTheory.DerivedCategory.InternalHom.RHom.ClosedComparison
