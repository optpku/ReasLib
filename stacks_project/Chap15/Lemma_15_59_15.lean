/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Associativity
import StacksCheckRecall

@[expose] public section

/-!
# Associativity of the derived tensor product

Lemma 15.59.15 (0BYJ): relative to an explicit ambient fixed-right model, derived tensor product
has an associativity isomorphism functorial in all three complexes. The reusable owner is
`CategoryTheory.DerivedCategory.DerivedTensor.Right`.

@stack 0BYJ
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory
open scoped DerivedTensorProduct

universe u

namespace CategoryTheory

variable {R : Type u} [CommRing R]

variable [MonoidalCategory (DerivedCategory (ModuleCat R))]

/- Lemma 15.59.15 (0BYJ): the canonical model-parametrized comparison and its naturality in
each of the three derived-complex variables. -/

end CategoryTheory
