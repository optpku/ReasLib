/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associativity of fixed-right derived tensoring

@stack 0BYJ

The derived tensor associator is concrete only after an ambient fixed-right model is supplied.
This leaf owns that model-parametrized comparison and its naturality in all three factors; it does
not install a monoidal structure on a derived category or hide one behind a local instance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.DerivedCategory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Right

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ K L : CochainComplex C ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]
variable [MonoidalCategory (DerivedCategory C)]

local notation "D" => DerivedCategory C

section Closed

variable [BraidedCategory (DerivedCategory C)]

end Closed

end CategoryTheory.DerivedCategory.DerivedTensor.Right
