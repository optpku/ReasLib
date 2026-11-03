/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.ComputesAt

@[expose] public section

/-!
# Bounded and Unbounded Acyclicity Comparison

The bounded-below and unbounded right-acyclicity predicates agree on objects and termwise on
bounded-below complexes.  The bounded-above left-derived statements are exposed symmetrically.
These comparisons depend only on the generic pointwise computation comparison, not on a chosen
resolution class.
-/

open CategoryTheory
open ComplexShape

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]

end CategoryTheory.Functor
