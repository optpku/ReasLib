/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Comparison

/-!
# Fibre products along projections of directed affine limits

The tail diagrams `i' ↦ X_{i'} ×_{X_i} T` and the identification of
`X ×_{X_i} T` with their inverse limit.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits (HasLimit Cone IsLimit)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
variable [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
variable (i : I) {T : AlgebraicSpace S} (g : T ⟶ D.obj (OrderDual.toDual i))

/-- A cofinal bound of the base stage and an arbitrary index, as a tail object. -/
def coneToD_bound (k : OrderDual I) : Tail i :=
  ⟨directedBound i (OrderDual.ofDual k), directedBound_le_left i (OrderDual.ofDual k)⟩

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
