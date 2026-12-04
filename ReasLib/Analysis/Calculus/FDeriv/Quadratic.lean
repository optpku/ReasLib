/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring

/-! # Fréchet derivatives of symmetric quadratic functions -/

namespace ContinuousLinearMap

universe u

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- For a symmetric continuous bilinear form `B` on a real normed space,
`y ↦ (1 / 2) B(y, y)` has Fréchet derivative `B(x, ·)` at `x`. -/
public theorem hasFDerivAt_half_self
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hB : B.toBilinForm.IsSymm) (x : H) :
    HasFDerivAt (fun y : H ↦ (1 / 2 : ℝ) * B y y) (B x) x := by
  have hQuad : HasFDerivAt (fun y : H ↦ B y y)
      (B.precompR H x (ContinuousLinearMap.id ℝ H) +
        B.precompL H (ContinuousLinearMap.id ℝ H) x) x := by
    simpa using
      B.hasFDerivAt_of_bilinear
        ((ContinuousLinearMap.id ℝ H).hasFDerivAt (x := x))
        ((ContinuousLinearMap.id ℝ H).hasFDerivAt (x := x))
  have hScale :
      (1 / 2 : ℝ) • (B.precompR H x (ContinuousLinearMap.id ℝ H) +
        B.precompL H (ContinuousLinearMap.id ℝ H) x) = B x := by
    ext y
    change (1 / 2 : ℝ) * (B x y + B y x) = B x y
    have hSymm : B y x = B x y := by
      simpa only [toBilinForm_apply] using hB.eq y x
    rw [hSymm]
    ring
  have hScaled := hQuad.const_smul (1 / 2 : ℝ)
  rw [hScale] at hScaled
  exact hScaled

/-- For a symmetric continuous bilinear form `B` and a continuous linear functional `ℓ`,
`y ↦ (1 / 2) B(y, y) - ℓ(y)` has Fréchet derivative `B(x, ·) - ℓ` at `x`. -/
public theorem hasFDerivAt_half_self_sub
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hB : B.toBilinForm.IsSymm)
    (ℓ : H →L[ℝ] ℝ) (x : H) :
    HasFDerivAt
      (fun y : H ↦ (1 / 2 : ℝ) * B y y - ℓ y)
      (B x - ℓ) x :=
  (B.hasFDerivAt_half_self hB x).sub ℓ.hasFDerivAt

/-- For a symmetric continuous bilinear form `B` and a continuous linear functional `ℓ`,
the Fréchet derivative of `y ↦ (1 / 2) B(y, y) - ℓ(y)` at `x` is `B(x, ·) - ℓ`. -/
public theorem fderiv_half_self_sub
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hB : B.toBilinForm.IsSymm)
    (ℓ : H →L[ℝ] ℝ) (x : H) :
    fderiv ℝ (fun y : H ↦ (1 / 2 : ℝ) * B y y - ℓ y) x = B x - ℓ :=
  (B.hasFDerivAt_half_self_sub hB ℓ x).fderiv

end ContinuousLinearMap
