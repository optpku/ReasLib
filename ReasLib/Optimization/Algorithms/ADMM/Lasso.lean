/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.SumComposition
public import ReasLib.Optimization.Proximal.L1
public import ReasLib.Optimization.Proximal.Quadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Split ADMM for the Lasso

The splitting of least squares with an ℓ¹ penalty introduces auxiliary
variables `z = A x` and `w = x`. Each step solves a linear system for
`x`, computes the quadratic proximal update for `z` by an affine
formula, and updates `w` by soft thresholding at `λ / ρ`. The two
multipliers are updated using their respective constraint residuals.

Iteration from a prescribed five-component state gives a trajectory of
the sum-composition ADMM scheme when the regularization weight is
nonnegative.
-/

@[expose] public section

noncomputable section

universe u v

section

open scoped RealInnerProductSpace

variable {ι : Type u} {κ : Type v}
variable [Fintype ι] [Fintype κ]

/-- A snapshot of the five blocks of split ADMM, with primal blocks `x`, `z`, and `w`
and multipliers `y1` and `y2`. -/
structure LassoADMM.IterateState (X Y : Type*) where
  x : X
  z : Y
  w : X
  y1 : Y
  y2 : X

/-- Initialize the five blocks of a split ADMM snapshot at their prescribed values. -/
def LassoADMM.initialState
    (x0 : EuclideanSpace ℝ ι) (z0 : EuclideanSpace ℝ κ) (w0 : EuclideanSpace ℝ ι)
    (y10 : EuclideanSpace ℝ κ) (y20 : EuclideanSpace ℝ ι) :
    LassoADMM.IterateState (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
  { x := x0
    z := z0
    w := w0
    y1 := y10
    y2 := y20 }

/-- The explicit `z`-update
`z^(k+1) = (ρ A x^(k+1) + y₁^k + b) / (ρ + 1)`. -/
def l1_regularized_least_squares_admm_v2_z_update
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (ρ : PosReal)
    (xNext : EuclideanSpace ℝ ι) (y1k : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  (1 / ((ρ : ℝ) + 1)) • ((ρ : ℝ) • A xNext + y1k + b)

-- Proof sketch: unfold `l1_regularized_least_squares_admm_v2_z_update`; the body is the
-- displayed affine average formula for `z^(k+1)`.
/-- Expanding the `z`-update yields the explicit affine formula
`(ρ A x^(k+1) + y₁^k + b) / (ρ + 1)`. -/
@[simp] theorem l1_regularized_least_squares_admm_v2_z_update_eq
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (ρ : PosReal)
    (xNext : EuclideanSpace ℝ ι) (y1k : EuclideanSpace ℝ κ) :
    l1_regularized_least_squares_admm_v2_z_update A b ρ xNext y1k =
      (1 / ((ρ : ℝ) + 1)) • ((ρ : ℝ) • A xNext + y1k + b) :=
  rfl

/-- The explicit threshold update
`w^(k+1) = softThreshold (λ / ρ) (x^(k+1) + (1 / ρ) y₂^k)`. -/
def l1_regularized_least_squares_admm_v2_w_update
    (ρ : PosReal) (lam : ℝ) (xNext y2k : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  softThreshold (lam / (ρ : ℝ)) (xNext + (1 / (ρ : ℝ)) • y2k)

-- Proof sketch: unfold `l1_regularized_least_squares_admm_v2_w_update`; the right-hand side is
-- definitionally the displayed thresholded formula for `w^(k+1)`.
/-- Expanding the `w`-update yields the thresholded formula
`softThreshold (λ / ρ) (x^(k+1) + (1 / ρ) y₂^k)`. -/
@[simp] theorem l1_regularized_least_squares_admm_v2_w_update_eq
    (ρ : PosReal) (lam : ℝ) (xNext y2k : EuclideanSpace ℝ ι) :
    l1_regularized_least_squares_admm_v2_w_update ρ lam xNext y2k =
      softThreshold (lam / (ρ : ℝ)) (xNext + (1 / (ρ : ℝ)) • y2k) :=
  rfl

/-- Under `0 ≤ λ`, the explicit soft-thresholding step is the corresponding
proximal update for the `ℓ¹` regularizer. -/
theorem l1_regularized_least_squares_admm_v2_w_update_mem_prox
    (ρ : PosReal) (lam : ℝ) (hlam : 0 ≤ lam) (xNext y2k : EuclideanSpace ℝ ι) :
    l1_regularized_least_squares_admm_v2_w_update ρ lam xNext y2k ∈
      prox[((((1 / ρ : PosReal) : EReal) •
        (fun x : EuclideanSpace ℝ ι ↦ ((lam * EuclideanSpace.l1Norm x : ℝ) : EReal))))]
        (xNext + (1 / (ρ : ℝ)) • y2k) := by
  have hscaled :
      ((((1 / ρ : PosReal) : EReal) •
        (fun x : EuclideanSpace ℝ ι ↦ ((lam * EuclideanSpace.l1Norm x : ℝ) : EReal)))) =
          fun x : EuclideanSpace ℝ ι ↦ (((lam / (ρ : ℝ)) * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul, EReal.coe_mul, div_eq_mul_inv]
    ac_rfl
  have hprox :=
    prox_euclidean_l1_eq_singleton_softThreshold
      (div_nonneg hlam ρ.2.le) (xNext + (1 / (ρ : ℝ)) • y2k)
  rw [l1_regularized_least_squares_admm_v2_w_update_eq, hscaled, hprox]
  simp

/-- The explicit affine-average step is the corresponding proximal update for
the least-squares block. -/
theorem l1_regularized_least_squares_admm_v2_z_update_mem_prox
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (ρ : PosReal)
    (xNext : EuclideanSpace ℝ ι) (y1k : EuclideanSpace ℝ κ) :
    l1_regularized_least_squares_admm_v2_z_update A b ρ xNext y1k ∈
      prox[((((1 / ρ : PosReal) : EReal) •
        (fun z : EuclideanSpace ℝ κ ↦ ((((1 / 2 : ℝ) * ‖z - b‖ ^ (2 : ℕ) : ℝ)) : EReal))))]
        (A xNext + (1 / (ρ : ℝ)) • y1k) := by
  classical
  let Aρ : Matrix κ κ ℝ := ((ρ : ℝ)⁻¹) • 1
  let c : EuclideanSpace ℝ κ := -((ρ : ℝ)⁻¹) • b
  let g : EuclideanSpace ℝ κ → EReal :=
    fun z : EuclideanSpace ℝ κ ↦ (((1 / 2 : ℝ) * ⟪Aρ.toEuclideanLin z, z⟫ + ⟪c, z⟫ : ℝ) : EReal)
  let d : ℝ := (1 / (2 * (ρ : ℝ))) * ‖b‖ ^ (2 : ℕ)
  have hρ_nonneg : 0 ≤ (ρ : ℝ)⁻¹ := (inv_pos.mpr ρ.2).le
  have hpsd : Aρ.PosSemidef := by
    simpa [Aρ] using
      (Matrix.PosDef.one : Matrix.PosDef (1 : Matrix κ κ ℝ)).posSemidef.smul hρ_nonneg
  have hscaled_fun :
      ((((1 / ρ : PosReal) : EReal) •
        (fun z : EuclideanSpace ℝ κ ↦ ((((1 / 2 : ℝ) * ‖z - b‖ ^ (2 : ℕ) : ℝ)) : EReal)))) =
          fun z : EuclideanSpace ℝ κ ↦ g z + (d : EReal) := by
    have hAρ_apply (z : EuclideanSpace ℝ κ) : Aρ.toEuclideanLin z = (ρ : ℝ)⁻¹ • z := by
      ext i
      change ((Aρ.mulVec z.ofLp) i = (((ρ : ℝ)⁻¹ • z).ofLp i))
      simp [Aρ, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext z
    have hinner : ⟪Aρ.toEuclideanLin z, z⟫ = (ρ : ℝ)⁻¹ * ‖z‖ ^ (2 : ℕ) := by
      rw [hAρ_apply z, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hreal :
        ((ρ : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖z - b‖ ^ (2 : ℕ))) =
          (1 / 2 : ℝ) * ⟪Aρ.toEuclideanLin z, z⟫ + ⟪c, z⟫ + d := by
      rw [hinner]
      simp [c, d, norm_sub_sq_real, real_inner_smul_right, real_inner_comm]
      ring
    simp only [g, PosReal.coe_div, PosReal.coe_one, one_div, EReal.coe_mul, EReal.coe_pow,
      Pi.smul_apply, smul_eq_mul]
    norm_num
    exact_mod_cast hreal
  have hprox_const := congrFun (prox_add_const g d) (A xNext + (1 / (ρ : ℝ)) • y1k)
  have hprox_g :
      prox[g] (A xNext + (1 / (ρ : ℝ)) • y1k) =
        prox[((((1 / ρ : PosReal) : EReal) •
          (fun z : EuclideanSpace ℝ κ ↦ ((((1 / 2 : ℝ) * ‖z - b‖ ^ (2 : ℕ) : ℝ)) : EReal))))]
          (A xNext + (1 / (ρ : ℝ)) • y1k) := by
    rw [← hscaled_fun] at hprox_const
    simpa using hprox_const.symm
  have hquad :
      prox[g] (A xNext + (1 / (ρ : ℝ)) • y1k) =
        {((Aρ + 1)⁻¹).toEuclideanLin (A xNext + (1 / (ρ : ℝ)) • y1k - c)} := by
    simpa [g] using
      prox_quadratic_affine_function_eq_singleton
        Aρ hpsd c (A xNext + (1 / (ρ : ℝ)) • y1k)
  have hcenter :
      ((Aρ + 1)⁻¹).toEuclideanLin (A xNext + (1 / (ρ : ℝ)) • y1k - c) =
        l1_regularized_least_squares_admm_v2_z_update A b ρ xNext y1k := by
    have hAρ_add : Aρ + 1 = (((ρ : ℝ)⁻¹ + 1 : ℝ) • (1 : Matrix κ κ ℝ)) := by
      ext i j
      by_cases hij : i = j <;> simp [Aρ, hij]
    rw [hAρ_add, l1_regularized_least_squares_admm_v2_z_update_eq]
    have hρ0 : (ρ : ℝ) ≠ 0 := ρ.2.ne'
    have hkinv : 0 < ((ρ : ℝ)⁻¹) := inv_pos.mpr ρ.2
    have hkpos : 0 < (((ρ : ℝ)⁻¹ + 1 : ℝ)) := by linarith
    have hk : (((ρ : ℝ)⁻¹ + 1 : ℝ)) ≠ 0 := hkpos.ne'
    ext i
    change ((((((ρ : ℝ)⁻¹ + 1 : ℝ) • (1 : Matrix κ κ ℝ))⁻¹).mulVec
        (A xNext + (1 / (ρ : ℝ)) • y1k - c).ofLp) i =
      (((1 / ((ρ : ℝ) + 1)) • ((ρ : ℝ) • A xNext + y1k + b)).ofLp i))
    have hinv : ((((ρ : ℝ)⁻¹ + 1 : ℝ) • (1 : Matrix κ κ ℝ))⁻¹) =
        ((((ρ : ℝ)⁻¹ + 1 : ℝ)⁻¹) • (1 : Matrix κ κ ℝ)) := by
      let unit := Units.mk0 ((ρ : ℝ)⁻¹ + 1) hk
      have hdet : IsUnit (1 : Matrix κ κ ℝ).det := by
        rw [Matrix.det_one]
        exact isUnit_one
      simpa [unit, Units.smul_def, inv_one] using
        (Matrix.inv_smul' (A := (1 : Matrix κ κ ℝ)) unit hdet)
    rw [hinv, Matrix.smul_mulVec]
    simp [c, Matrix.one_mulVec]
    field_simp [hρ0]
    ring
  rw [← hprox_g, hquad, hcenter]
  simp

/-- Advance a Lasso ADMM snapshot by solving the linear primal step, updating the two
auxiliary blocks, and adding each scaled constraint residual to its multiplier. -/
def LassoADMM.stateUpdate
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (lam : ℝ) (ρ : PosReal)
    (state : LassoADMM.IterateState (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) :
    LassoADMM.IterateState (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
  let xNext :=
    admm_sum_composition_v2_x_update ρ A.toContinuousLinearMap state.z state.y1 state.w
      state.y2
  let zNext := l1_regularized_least_squares_admm_v2_z_update A b ρ xNext state.y1
  let wNext := l1_regularized_least_squares_admm_v2_w_update ρ lam xNext state.y2
  { x := xNext
    z := zNext
    w := wNext
    y1 := admm_multiplier_update ρ A (-LinearMap.id) 0 state.y1 xNext zNext
    y2 :=
      admm_multiplier_update
        ρ
        (LinearMap.id : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
        (-LinearMap.id)
        0
        state.y2
        xNext
        wNext }

/-- Starting from the prescribed five blocks, apply the Lasso ADMM step once per successor
index. -/
def LassoADMM.iterateState
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (lam : ℝ) (ρ : PosReal)
    (x0 : EuclideanSpace ℝ ι) (z0 : EuclideanSpace ℝ κ) (w0 : EuclideanSpace ℝ ι)
    (y10 : EuclideanSpace ℝ κ) (y20 : EuclideanSpace ℝ ι) :
    ℕ → LassoADMM.IterateState (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)
  | 0 => LassoADMM.initialState x0 z0 w0 y10 y20
  | k + 1 => LassoADMM.stateUpdate A b lam ρ (LassoADMM.iterateState A b lam ρ x0 z0 w0 y10 y20 k)

/-- The `x`-iterate sequence for the `ℓ¹`-regularized least-squares split
problem. -/
def l1_regularized_least_squares_admm_v2_x
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (lam : ℝ) (ρ : PosReal)
    (x0 : EuclideanSpace ℝ ι) (z0 : EuclideanSpace ℝ κ) (w0 : EuclideanSpace ℝ ι)
    (y10 : EuclideanSpace ℝ κ) (y20 : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι :=
  fun k ↦ (LassoADMM.iterateState A b lam ρ x0 z0 w0 y10 y20 k).x

/-- The `z`-iterate sequence for the `ℓ¹`-regularized least-squares split
problem. -/
def l1_regularized_least_squares_admm_v2_z
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (lam : ℝ) (ρ : PosReal)
    (x0 : EuclideanSpace ℝ ι) (z0 : EuclideanSpace ℝ κ) (w0 : EuclideanSpace ℝ ι)
    (y10 : EuclideanSpace ℝ κ) (y20 : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ κ :=
  fun k ↦ (LassoADMM.iterateState A b lam ρ x0 z0 w0 y10 y20 k).z

/-- The threshold iterate sequence `w^k` for the `ℓ¹`-regularized least-squares
split problem. -/
def l1_regularized_least_squares_admm_v2_w
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (lam : ℝ) (ρ : PosReal)
    (x0 : EuclideanSpace ℝ ι) (z0 : EuclideanSpace ℝ κ) (w0 : EuclideanSpace ℝ ι)
    (y10 : EuclideanSpace ℝ κ) (y20 : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι :=
  fun k ↦ (LassoADMM.iterateState A b lam ρ x0 z0 w0 y10 y20 k).w

/-- The first dual-block sequence `y₁^k` for the `ℓ¹`-regularized least-squares
split problem. -/
def l1_regularized_least_squares_admm_v2_y1
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (lam : ℝ) (ρ : PosReal)
    (x0 : EuclideanSpace ℝ ι) (z0 : EuclideanSpace ℝ κ) (w0 : EuclideanSpace ℝ ι)
    (y10 : EuclideanSpace ℝ κ) (y20 : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ κ :=
  fun k ↦ (LassoADMM.iterateState A b lam ρ x0 z0 w0 y10 y20 k).y1

/-- The second dual-block sequence `y₂^k` for the `ℓ¹`-regularized least-squares
split problem. -/
def l1_regularized_least_squares_admm_v2_y2
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (lam : ℝ) (ρ : PosReal)
    (x0 : EuclideanSpace ℝ ι) (z0 : EuclideanSpace ℝ κ) (w0 : EuclideanSpace ℝ ι)
    (y10 : EuclideanSpace ℝ κ) (y20 : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι :=
  fun k ↦ (LassoADMM.iterateState A b lam ρ x0 z0 w0 y10 y20 k).y2

section

variable (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (lam : ℝ) (ρ : PosReal)
variable (x0 : EuclideanSpace ℝ ι) (z0 : EuclideanSpace ℝ κ) (w0 : EuclideanSpace ℝ ι)
    (y10 : EuclideanSpace ℝ κ) (y20 : EuclideanSpace ℝ ι)

/-- The `x`-iterate sequence starts at the prescribed initial point `x⁰ = x0`. -/
theorem l1_regularized_least_squares_admm_v2_x_zero :
    l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 0 = x0 := rfl

/-- The `z`-iterate sequence starts at the prescribed initial point `z⁰ = z0`. -/
theorem l1_regularized_least_squares_admm_v2_z_zero :
    l1_regularized_least_squares_admm_v2_z A b lam ρ x0 z0 w0 y10 y20 0 = z0 := rfl

/-- The threshold iterate sequence starts at the prescribed initial point `w⁰ = w0`. -/
theorem l1_regularized_least_squares_admm_v2_w_zero :
    l1_regularized_least_squares_admm_v2_w A b lam ρ x0 z0 w0 y10 y20 0 = w0 := rfl

/-- The first dual-block sequence starts at the prescribed initial point `y₁⁰ = y10`. -/
theorem l1_regularized_least_squares_admm_v2_y1_zero :
    l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 0 = y10 := rfl

/-- The second dual-block sequence starts at the prescribed initial point `y₂⁰ = y20`. -/
theorem l1_regularized_least_squares_admm_v2_y2_zero :
    l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 0 = y20 := rfl

/-- At every iteration `k`, the next `x`-iterate is given by the explicit linear solve. -/
theorem l1_regularized_least_squares_admm_v2_x_succ (k : ℕ) :
    l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1) =
      admm_sum_composition_v2_x_update
        ρ A.toContinuousLinearMap
        (l1_regularized_least_squares_admm_v2_z A b lam ρ x0 z0 w0 y10 y20 k)
        (l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 k)
        (l1_regularized_least_squares_admm_v2_w A b lam ρ x0 z0 w0 y10 y20 k)
        (l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 k) := rfl

/-- At every iteration `k`, the next `z`-iterate is given by the affine average formula. -/
theorem l1_regularized_least_squares_admm_v2_z_succ (k : ℕ) :
    l1_regularized_least_squares_admm_v2_z A b lam ρ x0 z0 w0 y10 y20 (k + 1) =
      l1_regularized_least_squares_admm_v2_z_update A b ρ
        (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1))
        (l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 k) := rfl

/-- At every iteration `k`, the next `w`-iterate is given by the soft-thresholding formula. -/
theorem l1_regularized_least_squares_admm_v2_w_succ (k : ℕ) :
    l1_regularized_least_squares_admm_v2_w A b lam ρ x0 z0 w0 y10 y20 (k + 1) =
      l1_regularized_least_squares_admm_v2_w_update ρ lam
        (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1))
        (l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 k) := rfl

/-- At every iteration `k`, the first dual block is obtained by the canonical ADMM affine
multiplier update specialized to `A x - z = 0`. -/
theorem l1_regularized_least_squares_admm_v2_y1_step (k : ℕ) :
    l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 (k + 1) =
      admm_multiplier_update
        ρ
        (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ)
        (-LinearMap.id : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ)
        (0 : EuclideanSpace ℝ κ)
        (l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 k : EuclideanSpace ℝ κ)
        (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1) : EuclideanSpace ℝ ι)
        (l1_regularized_least_squares_admm_v2_z A b lam ρ x0 z0 w0 y10 y20 (k + 1) : EuclideanSpace ℝ κ) :=
  rfl

/-- At every iteration `k`, the first dual block satisfies the affine recursion
`y₁^(k+1) = y₁^k + ρ (A x^(k+1) - z^(k+1))`. -/
theorem l1_regularized_least_squares_admm_v2_y1_succ (k : ℕ) :
    l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 (k + 1) =
      (l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 k)
      + (ρ : ℝ) • (A
        (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1)) -
      (l1_regularized_least_squares_admm_v2_z A b lam ρ x0 z0 w0 y10 y20 (k + 1))) :=
  by
    simpa [admm_multiplier_update, sub_eq_add_neg] using
      l1_regularized_least_squares_admm_v2_y1_step A b lam ρ x0 z0 w0 y10 y20 k

/-- At every iteration `k`, the second dual block is obtained by the canonical ADMM affine
multiplier update specialized to `x - w = 0`. -/
theorem l1_regularized_least_squares_admm_v2_y2_step (k : ℕ) :
    l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 (k + 1) =
      admm_multiplier_update
        ρ
        (LinearMap.id : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
        (-LinearMap.id)
        0
        (l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 k)
        (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1))
        (l1_regularized_least_squares_admm_v2_w A b lam ρ x0 z0 w0 y10 y20 (k + 1)) :=
  rfl

/-- At every iteration `k`, the second dual block satisfies the affine recursion
`y₂^(k+1) = y₂^k + ρ (x^(k+1) - w^(k+1))`. -/
theorem l1_regularized_least_squares_admm_v2_y2_succ (k : ℕ) :
    l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 (k + 1) =
      (l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 k)
      + (ρ : ℝ) • ((l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1)) -
      (l1_regularized_least_squares_admm_v2_w A b lam ρ x0 z0 w0 y10 y20 (k + 1))) := by
  simpa only [admm_multiplier_update_eq, LinearMap.id_apply, LinearMap.neg_apply,
    sub_eq_add_neg, neg_zero, add_zero] using
    l1_regularized_least_squares_admm_v2_y2_step A b lam ρ x0 z0 w0 y10 y20 k

/-- Under `0 ≤ λ`, the explicit iterates form the version-2 ADMM trajectory
for the `ℓ¹`/least-squares specialization. -/
theorem l1_regularized_least_squares_admm_v2_isADMMSumCompositionTrajectoryV2
    (hlam : 0 ≤ lam) :
    IsADMMSumCompositionTrajectoryV2
      ρ
      (fun x : EuclideanSpace ℝ ι ↦ ((lam * EuclideanSpace.l1Norm x : ℝ) : EReal))
      (fun z : EuclideanSpace ℝ κ ↦ (((1 / 2 : ℝ) * ‖z - b‖ ^ (2 : ℕ) : ℝ) : EReal))
      A.toContinuousLinearMap
      (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20)
      (l1_regularized_least_squares_admm_v2_w A b lam ρ x0 z0 w0 y10 y20)
      (l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20)
      (l1_regularized_least_squares_admm_v2_z A b lam ρ x0 z0 w0 y10 y20)
      (l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20)
      x0 w0 y20 z0 y10 :=
  { x_zero := l1_regularized_least_squares_admm_v2_x_zero A b lam ρ x0 z0 w0 y10 y20
    w_zero := l1_regularized_least_squares_admm_v2_w_zero A b lam ρ x0 z0 w0 y10 y20
    y2_zero := l1_regularized_least_squares_admm_v2_y2_zero A b lam ρ x0 z0 w0 y10 y20
    z_zero := l1_regularized_least_squares_admm_v2_z_zero A b lam ρ x0 z0 w0 y10 y20
    y1_zero := l1_regularized_least_squares_admm_v2_y1_zero A b lam ρ x0 z0 w0 y10 y20
    x_step := fun k ↦ l1_regularized_least_squares_admm_v2_x_succ A b lam ρ x0 z0 w0 y10 y20 k
    z_step := fun k ↦
      l1_regularized_least_squares_admm_v2_z_update_mem_prox A b ρ
      (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1))
      (l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20 k)
    w_step := fun k ↦
      l1_regularized_least_squares_admm_v2_w_update_mem_prox ρ lam hlam
      (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20 (k + 1))
      (l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20 k)
    y1_step := fun k ↦ l1_regularized_least_squares_admm_v2_y1_succ A b lam ρ x0 z0 w0 y10 y20 k
    y2_step := fun k ↦ l1_regularized_least_squares_admm_v2_y2_succ A b lam ρ x0 z0 w0 y10 y20 k }

namespace LassoADMM

/-- The explicit Lasso iterates satisfy the version-2 ADMM trajectory laws when the
regularization coefficient is nonnegative. -/
instance instIsADMMSumCompositionTrajectoryV2 [Fact (0 ≤ lam)] :
    IsADMMSumCompositionTrajectoryV2
      ρ
      (fun x : EuclideanSpace ℝ ι ↦ ((lam * EuclideanSpace.l1Norm x : ℝ) : EReal))
      (fun z : EuclideanSpace ℝ κ ↦ (((1 / 2 : ℝ) * ‖z - b‖ ^ (2 : ℕ) : ℝ) : EReal))
      A.toContinuousLinearMap
      (l1_regularized_least_squares_admm_v2_x A b lam ρ x0 z0 w0 y10 y20)
      (l1_regularized_least_squares_admm_v2_w A b lam ρ x0 z0 w0 y10 y20)
      (l1_regularized_least_squares_admm_v2_y2 A b lam ρ x0 z0 w0 y10 y20)
      (l1_regularized_least_squares_admm_v2_z A b lam ρ x0 z0 w0 y10 y20)
      (l1_regularized_least_squares_admm_v2_y1 A b lam ρ x0 z0 w0 y10 y20)
      x0 w0 y20 z0 y10 :=
  l1_regularized_least_squares_admm_v2_isADMMSumCompositionTrajectoryV2
    A b lam ρ x0 z0 w0 y10 y20 Fact.out

end LassoADMM

end

end
