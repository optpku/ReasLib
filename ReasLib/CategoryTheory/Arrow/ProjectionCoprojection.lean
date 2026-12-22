/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Biproduct Projection-Coprojection Arrows

This leaf supplies the canonical arrow `K ⊞ Z ⟶ Z ⊞ Q` obtained by a
biproduct projection followed by a biproduct coprojection, together with the
isomorphism-invariant predicate for this normal form.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory.Arrow

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Stacks 05QU: the canonical arrow from `K ⊞ Z` to `Z ⊞ Q` given by the
projection onto `Z` followed by the coprojection from `Z`. -/
@[stacks 05QU]
def projectionThenCoprojection (K Z Q : C) : Arrow C :=
  Arrow.mk (biprod.snd ≫ biprod.inl : K ⊞ Z ⟶ Z ⊞ Q)

/-- Stacks 05QU: an arrow is in biproduct projection-coprojection normal form
when it is isomorphic in `Arrow C` to `projectionThenCoprojection K Z Q` for
some `K`, `Z`, and `Q`. -/
@[stacks 05QU]
def IsProjectionThenCoprojection (f : Arrow C) : Prop :=
  ∃ K Z Q : C, IsIsomorphic f (projectionThenCoprojection K Z Q)

namespace IsProjectionThenCoprojection

end IsProjectionThenCoprojection

end CategoryTheory.Arrow
