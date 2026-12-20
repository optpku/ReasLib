/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.AffineSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Pair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-! # The finite part of the doubled-origin fold

The canonical fold from the affine line with doubled origin has four finite-part
points over zero. Precisely the three proper subsets of the two origins admit
étale lifts, and the finite-part functor is not an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePart

variable (k : Type u) [Field k]

/-- The base scheme `Spec k`. -/
abbrev base : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- The affine line `A¹_k`, as a scheme over `Spec k`. -/
abbrev affineLineOver : Over (base k) :=
  Over.mk (PuncturedAffineSpace.toBase (ULift.{u} (Fin 1)) k)

/-- The origin `Spec k` of the affine line, as a scheme over `Spec k`. -/
abbrev originOver : Over (base k) :=
  Over.mk (𝟙 (base k))

/-- The unique point of `Spec k`, as a point of the algebraic space `ofOver originOver`. -/
def originClosedPoint : Points (ofOver (originOver k)) :=
  Points.mk (FieldValuedPoint.of k (originOver k).hom (𝟙 _))

end AlgebraicGeometry.AlgebraicSpace.FinitePart
