/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Transport
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Uniqueness of Morphisms of Finite Postnikov Systems

This leaf records the three independent shifted-Hom vanishing criteria which
make a lift of a morphism of finite rows to a morphism of Postnikov systems
unique.  The criteria are named separately so applications can use the
weakest available hypothesis.
-/

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory

namespace PostnikovSystem.Morphism.Uniqueness

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D]

/-- Vanishing from every noninitial source-row object to the initial auxiliary object of a target
Postnikov system. -/
def Target.vanishing {n : ℕ} (X : ComposableArrows D n)
    {X' : ComposableArrows D n} (P' : PostnikovSystem X') : Prop :=
  ∀ a : Fin n, Subsingleton (ShiftedHom (X.obj a.castSucc) (P' 0) (a.1 : ℤ))

/-- Vanishing from the initial auxiliary object of a source Postnikov system to every noninitial
target-row object. -/
def Source.vanishing {n : ℕ} {X : ComposableArrows D n}
    (P : PostnikovSystem X) (X' : ComposableArrows D n) : Prop :=
  ∀ a : Fin n, Subsingleton (ShiftedHom (P 0) (X'.obj a.succ) (-((a.1 : ℤ) + 1)))

/-- Paired cross-vanishing between two finite rows. -/
def Cross.vanishing {n : ℕ} (X X' : ComposableArrows D n) : Prop :=
  ∀ ⦃a b : Fin (n + 1)⦄, b < a →
    Subsingleton (ShiftedHom (X.obj a) (X'.obj b) ((a.1 : ℤ) - b.1 - 1)) ∧
      Subsingleton (ShiftedHom (X.obj b) (X'.obj a) ((b.1 : ℤ) - a.1))

/-- The disjunction of the three standard uniqueness hypotheses for Postnikov-system
morphisms. -/
@[stacks 0FXE]
def vanishing {n : ℕ} {X X' : ComposableArrows D n}
    (P : PostnikovSystem X) (P' : PostnikovSystem X') : Prop :=
  Target.vanishing X P' ∨ Source.vanishing P X' ∨ Cross.vanishing X X'

end

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ m : ℤ, Functor.Additive (shiftFunctor D m)] [Pretriangulated D] [IsTriangulated D]

end

end PostnikovSystem.Morphism.Uniqueness

end CategoryTheory
