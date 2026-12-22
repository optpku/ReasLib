/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.GroupTheory.OrderOfElement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre.Quotient

/-!
# Integer points of the affine line and the fibre `F_{x,z}`

This module records the integer sections of `𝔸¹_K`, the corresponding points of `W`, the point
`x` of `X` coming from `t = 0`, the unique point `z` of `Spec(K)`, and the identification of
the fibre with the range of those integer points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AffineSpace
open AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre

/-- The section of `𝔸¹_K` over `Spec(K)` with coordinate `t = n`. -/
def integerSection (K : Type u) [Field K] [CharZero K] (n : ℤ) :
    (Spec (.of K)) ⟶ Scheme.affineSpaceOfRing 1 K :=
  homOfVector (𝟙 (Spec (.of K))) fun _ : ULift.{u} (Fin 1) ↦ (n : Γ((Spec (.of K)), ⊤))

/-- The closed point of `Spec(K)` viewed as a point of the affine line via `t = n`. -/
def integerSectionPoint (K : Type u) [Field K] [CharZero K] (n : ℤ) : Scheme.affineSpaceOfRing 1 K :=
  integerSection K n (IsLocalRing.closedPoint K)

end AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre
