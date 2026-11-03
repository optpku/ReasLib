/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Extension.Derived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded cohomological devissage

A two-sided bounded derived object is assembled from finitely many shifted cohomology objects.
Consequently, membership in any retract-stable property closed under finite coproducts and middle
terms of distinguished triangles can be detected on the degree-`q` single of its `q`-th
cohomology object.  No shift-stability assumption on the property is needed.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.BoundedDevissage

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end CategoryTheory.DerivedCategory.BoundedDevissage
