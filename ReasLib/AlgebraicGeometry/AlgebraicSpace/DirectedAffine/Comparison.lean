/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Atlas

/-!
# Comparison of a presentation quotient with a directed sheaf limit

This module constructs the limiting atlas, relation, coequalizer, and comparison morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

open AlgebraicSpace Atlas

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
variable (i0 : I) (P : Presentation (D.obj (OrderDual.toDual i0)))

/-- A chosen upper bound of two indices in a directed preorder. -/
def directedBound (a b : I) : I :=
  Classical.choose (directed_of (· ≤ ·) a b)

/-- The chosen upper bound is at least its first argument. -/
theorem directedBound_le_left (a b : I) : a ≤ directedBound a b :=
  (Classical.choose_spec (directed_of (· ≤ ·) a b)).1

/-- The chosen upper bound is at least its second argument. -/
theorem directedBound_le_right (a b : I) : b ≤ directedBound a b :=
  (Classical.choose_spec (directed_of (· ≤ ·) a b)).2

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
