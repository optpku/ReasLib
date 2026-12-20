/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sequential Inverse Systems

A sequential inverse system in a category `A` is a functor `ℕᵒᵖ ⥤ A`, i.e. a tower of
morphisms `⋯ → X₃ → X₂ → X₁ → X₀`.

This module provides the basic vocabulary (transition maps, shift, stagewise coproduct) used
by downstream chapters for the Mittag-Leffler condition and pro-objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory

/-- A sequential inverse system in `A` is a functor `ℕᵒᵖ ⥤ A`. -/
abbrev SequentialInverseSystem (A : Type u) [Category.{v} A] := ℕᵒᵖ ⥤ A

namespace SequentialInverseSystem

variable {A : Type u} [Category.{v} A]

/-- The family of objects underlying a sequential inverse system. -/
abbrev family (F : SequentialInverseSystem A) : ℕ → A :=
  fun n ↦ F.obj (op n)

/-- The transition morphism `F(j) ⟶ F(i)` for `i ≤ j`. -/
abbrev transitionMap (F : SequentialInverseSystem A) {i j : ℕ} (hij : i ≤ j) :
    F.obj (op j) ⟶ F.obj (op i) :=
  F.map (homOfLE hij).op

/-- The successor transition morphism `F(n+1) ⟶ F(n)`. -/
abbrev stepMap (F : SequentialInverseSystem A) (n : ℕ) :
    F.obj (op (n + 1)) ⟶ F.obj (op n) :=
  F.transitionMap (Nat.le_add_right n 1)

/-- The functor which reindexes a sequential inverse system by the tail beginning at `n`. -/
def tailFunctor (n : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  ({ toFun := fun i ↦ n + i
     monotone' := fun _ _ hij ↦ Nat.add_le_add_left hij n } : ℕ →o ℕ).toFunctor.op

/-- The tail of a sequential inverse system, shifted by `n`. -/
abbrev shift (F : SequentialInverseSystem A) (n : ℕ) : SequentialInverseSystem A :=
  tailFunctor n ⋙ F

/-- Evaluating a sequential inverse system shifted by `n` at stage `i` gives its original
stage `n + i`. -/
@[simp] theorem shift_obj (F : SequentialInverseSystem A) (n i : ℕ) :
    (F.shift n).obj (op i) = F.obj (op (n + i)) :=
  rfl

/-- The transition map from stage `j` to stage `i` after shifting by `n` is the original
transition map from `n + j` to `n + i`. -/
@[simp] theorem shift_transitionMap (F : SequentialInverseSystem A) (n : ℕ) {i j : ℕ}
    (hij : i ≤ j) :
    (F.shift n).transitionMap hij = F.transitionMap (Nat.add_le_add_left hij n) :=
  rfl

end SequentialInverseSystem

variable {A : Type u} [Category.{v} A]

/-- Shift a natural transformation of sequential inverse systems by whiskering with the tail
reindexing functor. -/
def NatTrans.shift {F G : SequentialInverseSystem A} (α : F ⟶ G) (n : ℕ) :
    F.shift n ⟶ G.shift n :=
  Functor.whiskerLeft (SequentialInverseSystem.tailFunctor n) α

end CategoryTheory
