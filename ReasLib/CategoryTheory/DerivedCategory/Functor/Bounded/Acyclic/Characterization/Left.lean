/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Properties

/-!
# Vanishing characterizations of left-acyclic objects

This file is the left-derived companion to the right-acyclic characterization API.  For a
bounded-above model it uses negative cohomological degrees, while Mathlib's projective-resolution
derived functors use positive homological degrees indexed by `ℕ`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

section BoundedAboveVanishes

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

end BoundedAboveVanishes

section BoundedAbove

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]
  
  (LF : DerivedCategory.Minus A ⥤ DerivedCategory.Minus B)

end BoundedAbove

section ProjectiveResolutionVanishes

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasProjectiveResolutions A]

/-- Stacks 015C: all strictly positive ordinary left-derived degrees of `F` vanish on `X`. -/
@[stacks 015C "ordinary left-derived positive-degree vanishing"]
abbrev LeftDerived.Vanishes.aboveZero (F : A ⥤ B) [F.Additive] (X : A) : Prop :=
  ∀ n : ℕ, IsZero ((F.leftDerived (n + 1)).obj X)

end ProjectiveResolutionVanishes

section Unbounded

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [HasProjectiveResolutions A]

end Unbounded

end CategoryTheory.Functor
