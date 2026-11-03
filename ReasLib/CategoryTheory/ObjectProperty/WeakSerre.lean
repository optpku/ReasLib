/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Weak Serre Classes

A weak Serre subcategory of an abelian category is a nonempty full subcategory satisfying the
four-out-of-five exactness criterion: in every exact sequence `A₀ → A₁ → A₂ → A₃ → A₄`,
membership of A₀, A₁, A₃, A₄ forces membership of A₂.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ObjectProperty

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A weak Serre subcategory is a nonempty full subcategory such that in every exact sequence
`A₀ ⟶ A₁ ⟶ A₂ ⟶ A₃ ⟶ A₄`, membership of `A₀`, `A₁`, `A₃`, and `A₄` forces membership of
`A₂`. -/
@[stacks 02MO]
class IsWeakSerreClass (P : ObjectProperty A) : Prop extends P.Nonempty where
  prop_X₂_of_exact₄ {S : ComposableArrows A 4} (hS : S.Exact)
      (h₀ : P (S.obj 0)) (h₁ : P (S.obj 1)) (h₃ : P (S.obj 3)) (h₄ : P (S.obj 4)) :
      P (S.obj 2)

variable (P : ObjectProperty A)

/-- The smallest weak Serre object property containing `P`. -/
def weakSerreClosure : ObjectProperty A :=
  sInf {Q : ObjectProperty A | IsWeakSerreClass Q ∧ P ≤ Q}

namespace weakSerreClosure

end weakSerreClosure

namespace IsClosedUnderExtensions

end IsClosedUnderExtensions

namespace IsWeakSerreClass

namespace Inclusion

end Inclusion

end IsWeakSerreClass

end CategoryTheory.ObjectProperty
