/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Additivity of exact functors

This module records the additive structure forced by finite-limit or
finite-colimit preservation between abelian categories.
-/

@[expose] public section

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable (F : A ⥤ B)

end CategoryTheory.Functor

namespace CategoryTheory.ExactFunctor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- A bundled exact functor between abelian categories carries its canonical
additive structure. -/
@[stacks 010N "bundled exact functors are additive"]
noncomputable instance additive (F : A ⥤ₑ B) : F.obj.Additive :=
  ((AdditiveFunctor.ofExact A B).obj F).property

end CategoryTheory.ExactFunctor
