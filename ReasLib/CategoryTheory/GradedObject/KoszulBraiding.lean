/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul braiding on graded modules

This file constructs the signed braiding on `ℤ`-graded modules over a commutative ring.  The
resulting symmetric-category structure is an explicit value rather than a global instance:
graded modules also carry the unsigned pointwise symmetric structure, so instance inference
cannot choose coherently between the two braidings.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.GradedObject.Monoidal

open CategoryTheory MonoidalCategory

variable {R : Type u} [CommRing R]

/-- The signed swap on the `(p, q)` homogeneous summand of a graded tensor product. -/
def koszulBraidingComponent (V W : GradedObject ℤ (ModuleCat R)) (p q : ℤ) :
    V p ⊗ W q ⟶ W q ⊗ V p :=
  ((p * q).negOnePow : R) • (β_ (V p) (W q)).hom

/-- The morphism on graded tensor products descended from all signed homogeneous swaps. -/
def koszulBraidingHom (V W : GradedObject ℤ (ModuleCat R)) : V ⊗ W ⟶ W ⊗ V :=
  fun n ↦ tensorObjDesc fun p q h ↦
    koszulBraidingComponent V W p q ≫
      ιTensorObj W V q p n (Eq.trans (add_comm q p) h)

end CategoryTheory.GradedObject.Monoidal
