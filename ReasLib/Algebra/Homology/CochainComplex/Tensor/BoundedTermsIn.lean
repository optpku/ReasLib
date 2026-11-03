/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise

/-!
# Tensor products of bounded termwise complexes

This file isolates the generic finite-antidiagonal argument for tensor products of bounded
cochain complexes.  The termwise property is required only to be closed under finite coproducts,
isomorphisms, and tensor products.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
variable [(curriedTensor C).Additive]
variable [∀ X : C, ((curriedTensor C).obj X).Additive]

variable (P : ObjectProperty C) [P.IsClosedUnderFiniteCoproducts]
variable [P.IsClosedUnderIsomorphisms] [ObjectProperty.TensorLE P P P]

end CochainComplex
