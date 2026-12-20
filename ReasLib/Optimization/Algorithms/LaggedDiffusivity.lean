/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import ReasLib.Optimization.Algorithms.Initialization
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lagged diffusivity for discrete inverse problems

The diffusion matrix `L(x)` at the current iterate enters both the gradient
`Kᵀ (K x - d) + α L(x) x` and the approximate Hessian `Kᵀ K + α L(x)`.
The run clauses specify the initial point, the negative inverse-Hessian step
stored at the successor index, and the iterate update using the currently
stored step.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

@[expose] public section

open scoped Matrix

universe u v

namespace LaggedDiffusivity

/-- A sequence of lagged-diffusivity iterates starts at the prescribed vector `f0`. -/
abbrev IsInitialized {ι : Type u} (f0 : ι → ℝ) (f : ℕ → ι → ℝ) : Prop :=
  _root_.Optimization.IsInitialized f0 f

/-- The zeroth iterate of a sequence initialized at `f0` equals `f0`. -/
theorem IsInitialized.init_eq {ι : Type u} {f0 : ι → ℝ} {f : ℕ → ι → ℝ}
    (h : IsInitialized f0 f) :
    f 0 = f0 :=
  h

/-- At each iterate `f v`, the stored diffusion matrix `Lv v` equals the value of the
diffusion rule `L` at `f v`. -/
abbrev HasDiffusionAssignment {ι : Type u}
    (L : (ι → ℝ) → Matrix ι ι ℝ)
    (f : ℕ → ι → ℝ) (Lv : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ℕ, Lv v = L (f v)

/-- The diffusion assignment gives `Lv v = L (f v)` at index `v`. -/
theorem HasDiffusionAssignment.eq {ι : Type u}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {f : ℕ → ι → ℝ} {Lv : ℕ → Matrix ι ι ℝ}
    (h : HasDiffusionAssignment L f Lv) (v : ℕ) :
    Lv v = L (f v) :=
  h v

/-- The gradient at each iterate is the sum of the forward residual acted on by
`Kᵀ` and the diffusion action scaled by `α`. The rows of `K` index data
and its columns index the unknown. -/
abbrev HasGradientFormula {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (K : Matrix κ ι ℝ) (d : κ → ℝ) (α : ℝ)
    (f g : ℕ → ι → ℝ) (Lv : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ℕ,
    g v =
      Matrix.mulVec Kᵀ (Matrix.mulVec K (f v) - d) +
        α • Matrix.mulVec (Lv v) (f v)

/-- The gradient formula at index `v` expresses `g v` through the residual
`K.mulVec (f v) - d` and the stored diffusion matrix `Lv v`. -/
theorem HasGradientFormula.eq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {f g : ℕ → ι → ℝ} {Lv : ℕ → Matrix ι ι ℝ}
    (h : HasGradientFormula K d α f g Lv) (v : ℕ) :
    g v =
      Matrix.mulVec Kᵀ (Matrix.mulVec K (f v) - d) +
        α • Matrix.mulVec (Lv v) (f v) :=
  h v

/-- If the gradient formula and the diffusion assignment hold, the gradient at
index `v` uses the diffusion matrix `L (f v)` directly. -/
theorem HasGradientFormula.eq_expanded {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {f g : ℕ → ι → ℝ} {Lv : ℕ → Matrix ι ι ℝ}
    (h_gradient : HasGradientFormula K d α f g Lv)
    (h_diffusion : HasDiffusionAssignment L f Lv) (v : ℕ) :
    g v =
      Matrix.mulVec Kᵀ (Matrix.mulVec K (f v) - d) +
        α • Matrix.mulVec (L (f v)) (f v) := by
  -- First read off the stored gradient identity at iterate `v`.
  rw [HasGradientFormula.eq h_gradient v]
  -- Then substitute the diffusion rule evaluated at the current iterate.
  rw [HasDiffusionAssignment.eq h_diffusion v]

/-- The approximate Hessian at each iterate is the Gram matrix `Kᵀ * K` plus
`α` times the stored diffusion matrix. The rows of `K` index data and its
columns index the unknown. -/
abbrev HasApproximateHessianFormula {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (K : Matrix κ ι ℝ) (α : ℝ)
    (Lv H : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ℕ, H v = Kᵀ * K + α • Lv v

/-- The approximate-Hessian formula gives `H v = Kᵀ * K + α • Lv v` at index `v`. -/
theorem HasApproximateHessianFormula.eq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {α : ℝ}
    {Lv H : ℕ → Matrix ι ι ℝ}
    (h : HasApproximateHessianFormula K α Lv H) (v : ℕ) :
    H v = Kᵀ * K + α • Lv v :=
  h v

/-- If the approximate-Hessian formula and the diffusion assignment hold,
the approximate Hessian at index `v` is `Kᵀ * K + α • L (f v)`. -/
theorem HasApproximateHessianFormula.eq_expanded {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {K : Matrix κ ι ℝ} {α : ℝ}
    {f : ℕ → ι → ℝ} {Lv H : ℕ → Matrix ι ι ℝ}
    (h_hessian : HasApproximateHessianFormula K α Lv H)
    (h_diffusion : HasDiffusionAssignment L f Lv) (v : ℕ) :
    H v = Kᵀ * K + α • L (f v) := by
  -- First expose the stored Hessian identity at iterate `v`.
  rw [HasApproximateHessianFormula.eq h_hessian v]
  -- Then substitute the diffusion rule evaluated at the current iterate.
  rw [HasDiffusionAssignment.eq h_diffusion v]

/-- The step at index `v + 1` is the negative action of the total matrix inverse
of `H v` on the gradient `g v`. -/
abbrev HasShiftedStepFormula {ι : Type u}
    [Fintype ι] [DecidableEq ι]
    (g s : ℕ → ι → ℝ) (H : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ℕ,
    s (v + 1) = -Matrix.mulVec ((H v)⁻¹) (g v)

/-- The shifted-step formula gives `s (v + 1)` as the negative action of the
total inverse of `H v` on `g v`. -/
theorem HasShiftedStepFormula.eq {ι : Type u}
    [Fintype ι] [DecidableEq ι]
    {g s : ℕ → ι → ℝ} {H : ℕ → Matrix ι ι ℝ}
    (h : HasShiftedStepFormula g s H) (v : ℕ) :
    s (v + 1) = -Matrix.mulVec ((H v)⁻¹) (g v) :=
  h v

/-- If the shifted-step and approximate-Hessian formulas hold, the quasi-Newton
step `s (v + 1)` uses the total inverse of `Kᵀ * K + α • Lv v` acting
negatively on `g v`. -/
theorem HasShiftedStepFormula.eq_expanded {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {α : ℝ}
    {g s : ℕ → ι → ℝ} {Lv H : ℕ → Matrix ι ι ℝ}
    (h_step : HasShiftedStepFormula g s H)
    (h_hessian : HasApproximateHessianFormula K α Lv H) (v : ℕ) :
    s (v + 1) = -Matrix.mulVec ((Kᵀ * K + α • Lv v)⁻¹) (g v) := by
  -- Start from the stored shifted-step identity at iterate `v`.
  rw [HasShiftedStepFormula.eq h_step v]
  -- Then substitute the Gram matrix plus the scaled diffusion matrix.
  rw [HasApproximateHessianFormula.eq h_hessian v]

/-- The iterate at index `v + 1` is the sum of the iterate `f v` and the
step `s v` at the current index. -/
abbrev HasIterateUpdate {ι : Type u}
    (f s : ℕ → ι → ℝ) : Prop :=
  ∀ v : ℕ,
    f (v + 1) = f v + s v

/-- The iterate update at index `v` gives `f (v + 1) = f v + s v`. -/
theorem HasIterateUpdate.iterate_eq {ι : Type u}
    {f s : ℕ → ι → ℝ}
    (h : HasIterateUpdate f s) (v : ℕ) :
    f (v + 1) = f v + s v :=
  h v

end LaggedDiffusivity
