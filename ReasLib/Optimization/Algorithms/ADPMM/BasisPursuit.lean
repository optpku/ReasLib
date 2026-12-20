/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADPMM.SoftThreshold
public import ReasLib.Optimization.Proximal.Indicator

/-!
# AD-LPMM for basis pursuit

For the problem of minimizing the unit-weight ℓ¹ norm subject to
`A x = b`, the auxiliary block stays at `b` through the proximal update
of the singleton indicator. The primal iterator applies coordinatewise
soft thresholding after an adjoint residual step, and the multiplier
adds the new feasibility residual scaled by the penalty. These iterates
satisfy the AD-LPMM trajectory laws.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v

section

variable {Y : Type u} {ι : Type v}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [Fintype ι]

/-- The basis-pursuit primal linearization parameter is `ρ L`, where `L` is the positive
unit-penalty linearization bound of `A`. -/
abbrev ad_lpmm_basis_pursuit_alpha_parameter
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (ρ : PosReal)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A) :
    ADLPMMLinearizationParameter ρ A :=
  ⟨⟨(ρ : ℝ) * adlpmm_linearization_bound (1 : PosReal) A, mul_pos ρ.2 hL⟩,
    by simp [adlpmm_linearization_bound]⟩

omit [FiniteDimensional ℝ Y] in
/-- Coercing the basis-pursuit `x`-linearization parameter to `ℝ` returns `α = ρ L`. -/
@[simp] theorem ad_lpmm_basis_pursuit_alpha_parameter_coe
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (ρ : PosReal)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A) :
    ((ad_lpmm_basis_pursuit_alpha_parameter A ρ hL : PosReal) : ℝ) =
      (ρ : ℝ) * adlpmm_linearization_bound (1 : PosReal) A := rfl

/-- The penalty `ρ` is an admissible linearization parameter for the negative identity
in the fixed constraint block. -/
abbrev ad_lpmm_basis_pursuit_beta_parameter
    (ρ : PosReal) :
    ADLPMMLinearizationParameter ρ (-LinearMap.id : Y →ₗ[ℝ] Y) :=
  ⟨ρ, adlpmm_linearization_bound_neg_id_le ρ⟩

/-- Coercing the basis-pursuit `z`-linearization parameter to `PosReal` returns `β = ρ`. -/
@[simp] theorem ad_lpmm_basis_pursuit_beta_parameter_coe
    (ρ : PosReal) :
    ((ad_lpmm_basis_pursuit_beta_parameter ρ :
        ADLPMMLinearizationParameter ρ (-LinearMap.id : Y →ₗ[ℝ] Y)) : PosReal) = ρ := rfl

/-- The basis-pursuit primal update uses weight one and a fixed constraint value `b`.
The unit-penalty linearization bound of `A` must be positive. -/
abbrev ad_lpmm_basis_pursuit_x_update
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (ρ : PosReal)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (xk : EuclideanSpace ℝ ι) (b yk : Y) : EuclideanSpace ℝ ι :=
  ADPMM.softThresholdXUpdate A ρ (ad_lpmm_basis_pursuit_alpha_parameter A ρ hL) 1 xk b yk

-- The public iterate equations unfold through this private recursive pair.
set_option backward.privateInPublic true in
/-- The recursive basis-pursuit state stores the primal iterate and multiplier while
the constraint block stays fixed at `b`. -/
private def basisPursuitState
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) :
    ℕ → EuclideanSpace ℝ ι × Y
  | 0 => (x0, y0)
  | k + 1 =>
      let statek := basisPursuitState ρ A hL b x0 y0 k
      let xNext := ad_lpmm_basis_pursuit_x_update A ρ hL statek.1 b statek.2
      (xNext, admm_multiplier_update ρ A (-LinearMap.id) 0 statek.2 xNext b)

-- Expose the projection equation while keeping the recursive pair private.
set_option backward.privateInPublic true in
/-- The basis-pursuit primal sequence recursively applies the weight-one soft-threshold
update with the constraint block fixed at `b`. -/
def ad_lpmm_basis_pursuit_x
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) :
    ℕ → EuclideanSpace ℝ ι :=
  fun k ↦ (basisPursuitState ρ A hL b x0 y0 k).1

-- Expose the projection equation while keeping the recursive pair private.
set_option backward.privateInPublic true in
/-- The basis-pursuit multiplier sequence recursively applies the affine multiplier update
with the constraint block fixed at `b`. -/
def ad_lpmm_basis_pursuit_y
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) :
    ℕ → Y :=
  fun k ↦ (basisPursuitState ρ A hL b x0 y0 k).2

section

/-- The basis-pursuit `x`-sequence starts from `x^0 = x0`. -/
theorem ad_lpmm_basis_pursuit_x_zero
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) :
    ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 0 = x0 := by
  -- Evaluating the recursive state at `0` exposes the initial `x`-component.
  rfl

/-- The basis-pursuit multiplier sequence starts from `y^0 = y0`. -/
theorem ad_lpmm_basis_pursuit_y_zero
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) :
    ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 0 = y0 := by
  -- Evaluating the recursive state at `0` exposes the initial multiplier.
  rfl

/-- At every iteration, the next basis-pursuit primal iterate applies the weight-one
soft-threshold update to the current state and the fixed constraint value `b`. -/
theorem ad_lpmm_basis_pursuit_x_succ
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) (k : ℕ) :
    ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 (k + 1) =
      ad_lpmm_basis_pursuit_x_update A ρ hL
        (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 k)
        b
        (ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 k) := by
  -- One recursive unfolding shows that the next `x`-iterate is the stored update.
  rfl

/-- Scaling the unit-weight Euclidean ℓ¹ penalty by the reciprocal of a positive
parameter `α` gives the pointwise penalty `x ↦ (1 / α) * ‖x‖₁`. -/
theorem basisPursuitScaledL1Regularizer_eq
    (α : PosReal) :
    ((((1 / α : PosReal) : EReal) •
        (fun x : EuclideanSpace ℝ ι ↦
          ((((1 : NNReal) : ℝ) * EuclideanSpace.l1Norm x : ℝ) : EReal))) :
        EuclideanSpace ℝ ι → EReal) =
      fun x : EuclideanSpace ℝ ι ↦ ((((1 : ℝ) / (α : ℝ)) * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
  -- Normalize the pointwise scaling on the specialized basis-pursuit `ℓ¹` penalty.
  funext x
  simp [Pi.smul_apply, smul_eq_mul, EReal.coe_mul, div_eq_mul_inv]

/-- The basis-pursuit primal update is soft-thresholding at `1 / α` with the adjoint
correction written using the negative identity constraint map and zero offset. -/
theorem basisPursuitXUpdate_eq_ownerCenterSoftThreshold
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (xk : EuclideanSpace ℝ ι) (yk : Y) :
    ad_lpmm_basis_pursuit_x_update A ρ hL xk b yk =
      softThreshold ((1 : ℝ) / ((ad_lpmm_basis_pursuit_alpha_parameter A ρ hL : PosReal) : ℝ))
        (xk - (((ρ / (ad_lpmm_basis_pursuit_alpha_parameter A ρ hL : PosReal)) : PosReal) : ℝ) •
          A.adjoint (A xk + (-LinearMap.id : Y →ₗ[ℝ] Y) b - (0 : Y) + (1 / (ρ : ℝ)) • yk)) := by
  have hcenter :
      A xk - b + (1 / (ρ : ℝ)) • yk =
        A xk + (-LinearMap.id : Y →ₗ[ℝ] Y) b - (0 : Y) + (1 / (ρ : ℝ)) • yk := by
    simp only [sub_eq_add_neg, LinearMap.neg_apply, LinearMap.id_apply, neg_zero, zero_add,
      add_left_comm, add_comm]
  simp only [ad_lpmm_basis_pursuit_x_update, ADPMM.softThresholdXUpdate, NNReal.coe_one,
    hcenter]

/-- The weight-one basis-pursuit primal update belongs to the AD-LPMM proximal step
with the constraint block fixed at `b`. -/
theorem ad_lpmm_basis_pursuit_x_update_mem_adlpmm_x_step
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (xk : EuclideanSpace ℝ ι) (yk : Y) :
    ad_lpmm_basis_pursuit_x_update A ρ hL xk b yk ∈
      adlpmm_x_step
        (fun x ↦ ((((1 : NNReal) : ℝ) * EuclideanSpace.l1Norm x : ℝ) : EReal)) ρ
        (ad_lpmm_basis_pursuit_alpha_parameter A ρ hL) A (-LinearMap.id) 0
        xk
        b
        yk := by
  exact ADPMM.softThresholdXUpdate_mem A ρ (ad_lpmm_basis_pursuit_alpha_parameter A ρ hL)
    1 xk b yk

/-- The next basis-pursuit primal iterate belongs to the AD-LPMM proximal step for the
unit-weight ℓ¹ penalty and the fixed constraint value `b`. -/
theorem ad_lpmm_basis_pursuit_x_succ_mem_adlpmm_x_step
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (x0 : EuclideanSpace ℝ ι) (y0 : Y) (k : ℕ) :
    ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 (k + 1) ∈
      adlpmm_x_step
        (fun x ↦ ((((1 : NNReal) : ℝ) * EuclideanSpace.l1Norm x : ℝ) : EReal)) ρ
        (ad_lpmm_basis_pursuit_alpha_parameter A ρ hL) A (-LinearMap.id) 0
        (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 k)
        b
        (ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 k) := by
  -- First unfold the recursive successor once, then reuse the stable one-step bridge.
  rw [ad_lpmm_basis_pursuit_x_succ]
  simpa using
    ad_lpmm_basis_pursuit_x_update_mem_adlpmm_x_step
      ρ A b hL
      (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 k)
      (ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 k)

/-- The basis-pursuit primal successor soft-thresholds at `1 / (L ρ)` after an adjoint
residual correction with coefficient `1 / L`. -/
theorem ad_lpmm_basis_pursuit_x_succ_eq
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) (k : ℕ) :
    ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 (k + 1) =
      softThreshold ((1 : ℝ) / (adlpmm_linearization_bound (1 : PosReal) A * (ρ : ℝ)))
        (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 k -
          (1 / adlpmm_linearization_bound (1 : PosReal) A : ℝ) •
            A.adjoint
              (A (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 k) - b +
                (1 / (ρ : ℝ)) • ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 k)) := by
  have hρα :
      (((ρ / (ad_lpmm_basis_pursuit_alpha_parameter A ρ hL : PosReal)) : PosReal) : ℝ) =
        (1 / adlpmm_linearization_bound (1 : PosReal) A : ℝ) := by
    -- Rewrite the coefficient `(ρ / α)` using the basis-pursuit specialization `α = ρ L`.
    have hρ0 : (ρ : ℝ) ≠ 0 := ρ.2.ne'
    rw [PosReal.coe_div, ad_lpmm_basis_pursuit_alpha_parameter_coe]
    field_simp [hρ0]
  -- Expand one recursive step and normalize the two scalar coefficients in the soft threshold.
  rw [ad_lpmm_basis_pursuit_x_succ, ad_lpmm_basis_pursuit_x_update,
    ADPMM.softThresholdXUpdate, hρα]
  simp [mul_comm]

/-- At every iteration `k`, the next basis-pursuit multiplier iterate is the canonical affine
multiplier update specialized to `z^k = b`. -/
theorem ad_lpmm_basis_pursuit_y_succ
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) (k : ℕ) :
    ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 (k + 1) =
      admm_multiplier_update ρ A (-LinearMap.id) 0
        (ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 k)
        (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 (k + 1))
        b := by
  -- One recursive unfolding shows that the next multiplier is the stored affine update.
  rfl

/-- The basis-pursuit multiplier successor adds the scaled feasibility residual
`ρ • (A x^(k+1) - b)` to the current multiplier. -/
theorem ad_lpmm_basis_pursuit_y_succ_eq
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (b : Y) (x0 : EuclideanSpace ℝ ι) (y0 : Y) (k : ℕ) :
    ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 (k + 1) =
      ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 k +
        (ρ : ℝ) • (A (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 (k + 1)) - b) := by
  -- Specialize the canonical ADMM affine update to the fixed branch `z^k = b`.
  rw [ad_lpmm_basis_pursuit_y_succ]
  rw [admm_multiplier_update_eq]
  simp [sub_eq_add_neg]

/-- For arbitrary primal and multiplier inputs, the singleton indicator makes `b`
an admissible next iterate of the constraint block initialized at `b`. -/
theorem singletonIndicator_point_mem_adlpmm_z_step
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y)
    (xNext : EuclideanSpace ℝ ι) (yk : Y) :
    b ∈ adlpmm_z_step (extendedIndicator ({b} : Set Y)) ρ
      ((ad_lpmm_basis_pursuit_beta_parameter ρ :
          ADLPMMLinearizationParameter ρ (-LinearMap.id : Y →ₗ[ℝ] Y)) : PosReal)
      A (-LinearMap.id) 0 xNext b yk := by
  let β : PosReal :=
    ((ad_lpmm_basis_pursuit_beta_parameter ρ :
        ADLPMMLinearizationParameter ρ (-LinearMap.id : Y →ₗ[ℝ] Y)) : PosReal)
  let center : Y :=
    b - ((ρ / β : PosReal) : ℝ) •
      (-LinearMap.id : Y →ₗ[ℝ] Y).adjoint
        (A xNext + (-LinearMap.id : Y →ₗ[ℝ] Y) b - 0 + (1 / (ρ : ℝ)) • yk)
  have hprox :
      prox[((((1 / β : PosReal) : EReal) • extendedIndicator ({b} : Set Y)))] center =
        {projectionPoint ({b} : Set Y) (Set.singleton_nonempty b) isClosed_singleton
          (convex_singleton b) center} := by
    -- The prox of a scaled singleton indicator is the singleton metric projection onto `{b}`.
    simpa [center] using
      prox_scaledExtendedIndicator_eq_singleton_metricProjection
        ({b} : Set Y)
        (Set.singleton_nonempty b)
        isClosed_singleton
        (convex_singleton b)
        (1 / β : PosReal)
        center
  -- Unfold the `z`-step and replace the proximal map of the scaled singleton indicator by the
  -- singleton metric projection at the same center.
  rw [mem_adlpmm_z_step_iff, hprox]
  -- The metric projection onto a singleton lands at its unique point.
  have hmem :
      projectionPoint ({b} : Set Y) (Set.singleton_nonempty b) isClosed_singleton
        (convex_singleton b) center
        ∈ ({b} : Set Y) :=
    projectionPoint_mem
      ({b} : Set Y)
      (Set.singleton_nonempty b)
      isClosed_singleton
      (convex_singleton b)
      center
  have hprojection :
      projectionPoint ({b} : Set Y) (Set.singleton_nonempty b) isClosed_singleton
        (convex_singleton b) center =
        b := by
    exact Set.mem_singleton_iff.mp hmem
  rw [Set.mem_singleton_iff, hprojection]

/-- The basis-pursuit iterates form an AD-LPMM trajectory for the unit-weight ℓ¹ penalty
and the singleton indicator of `{b}`, with `α = ρ L`, `β = ρ`, and `z` constantly `b`. -/
theorem ad_lpmm_basis_pursuit_trajectory
    (ρ : PosReal) (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y)
    (hL : 0 < adlpmm_linearization_bound (1 : PosReal) A)
    (x0 : EuclideanSpace ℝ ι) (y0 : Y) :
    IsADLPMMTrajectory ρ A (-LinearMap.id) 0
      (ad_lpmm_basis_pursuit_alpha_parameter A ρ hL) (ad_lpmm_basis_pursuit_beta_parameter ρ)
      (fun x ↦ ((((1 : NNReal) : ℝ) * EuclideanSpace.l1Norm x : ℝ) : EReal))
      (extendedIndicator ({b} : Set Y))
      (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0) (fun _ ↦ b)
      (ad_lpmm_basis_pursuit_y ρ A hL b x0 y0) x0 b y0 := by
  refine
    { x_zero := ?_
      z_zero := ?_
      y_zero := ?_
      x_step := ?_
      z_step := ?_
      y_step := ?_ }
  · -- The recursive basis-pursuit `x`-sequence starts from the prescribed `x0`.
    simpa using ad_lpmm_basis_pursuit_x_zero ρ A hL b x0 y0
  · -- The frozen `z`-branch is constantly equal to `b`.
    rfl
  · -- The recursive multiplier sequence starts from the prescribed `y0`.
    simpa using ad_lpmm_basis_pursuit_y_zero ρ A hL b x0 y0
  · intro k
    -- Reuse the one-step `x` bridge after matching the constant `z`-branch.
    simpa using ad_lpmm_basis_pursuit_x_succ_mem_adlpmm_x_step ρ A b hL x0 y0 k
  · intro k
    -- The singleton indicator forces every `z`-update to remain at the fixed point `b`.
    simpa using
      singletonIndicator_point_mem_adlpmm_z_step
        ρ
        A
        b
        (ad_lpmm_basis_pursuit_x ρ A hL b x0 y0 (k + 1))
        (ad_lpmm_basis_pursuit_y ρ A hL b x0 y0 k)
  · intro k
    -- The multiplier recursion is already the canonical affine ADMM update.
    simpa using ad_lpmm_basis_pursuit_y_succ ρ A hL b x0 y0 k

end

end
