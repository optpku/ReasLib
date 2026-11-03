/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineSpace

variable {k : Type u} [Field k] {n : ℕ}

/-- The endomorphism of affine space sending coordinate `i` to
`x_i + x_j ^ d` and fixing every other coordinate. -/
def elementaryShearHom (i j : Fin n) (d : ℕ) :
    𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  homOfVector (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) fun l ↦
    if l = ULift.up i then
      coord (Spec (.of k)) (ULift.up i) + coord (Spec (.of k)) (ULift.up j) ^ d
    else coord (Spec (.of k)) l

/-- The endomorphism inverse to `elementaryShearHom` when `i ≠ j`, obtained by
subtracting `x_j ^ d` from coordinate `i`. -/
def elementaryShearInvHom (i j : Fin n) (d : ℕ) :
    𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  homOfVector (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) fun l ↦
    if l = ULift.up i then
      coord (Spec (.of k)) (ULift.up i) - coord (Spec (.of k)) (ULift.up j) ^ d
    else coord (Spec (.of k)) l

end AlgebraicGeometry.AffineSpace
