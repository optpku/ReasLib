/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact functors on derived nonnegative complexes

This file compares the bounded-below and unbounded realizations of a nonnegative cochain complex,
then proves that the resulting derived realization commutes canonically with an exact functor.
It is the change-of-coefficients interface needed whenever a naturally nonnegative complex is
first localized in `D⁺` and later viewed in an unbounded derived category.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CochainComplex.Nat

variable (A : Type uA) [Category.{vA} A] [Abelian A] [HasDerivedCategory.{w} A]

end CochainComplex.Nat

namespace CategoryTheory.ExactFunctor.MapDerivedCategory

variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Category.{vB} B]
variable [Abelian A] [Abelian B]
variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

end CategoryTheory.ExactFunctor.MapDerivedCategory

namespace CategoryTheory.ExactFunctor.Derived.Nat

variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Category.{vB} B]
variable [Abelian A] [Abelian B]
variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

end CategoryTheory.ExactFunctor.Derived.Nat
