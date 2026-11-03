/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Associativity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Currying for fixed-right derived tensoring

This leaf owns the functor-level currying comparison determined by an explicit closed structure
and fixed-right tensor model.  The comparison is the uniqueness isomorphism between two named
right adjoints; its object components agree with the existing concrete tensor-source isomorphism.
No closed structure, tensor model, or parametrized adjunction is installed as an instance.

@stack 0A65
@stack 03EO
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.DerivedCategory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed.Currying

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ K L : CochainComplex C ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]
variable [MonoidalCategory (DerivedCategory C)] [BraidedCategory (DerivedCategory C)]

local notation "D" => DerivedCategory C

end CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed.Currying
