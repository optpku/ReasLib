/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Feasibility.FiniteIntersectionProjection
public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Constraints.PolyhedralHalfspace
public import ReasLib.Optimization.Proximal.Indicator
public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Optimization.Applications.Denoising
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Tactic
public import ReasLib.Optimization.Algorithms.ProximalGradient.AcceleratedDual

/-!
# Dual proximal gradient for polyhedral projection

To project a point `d` onto `{x | A x ≤ b}`, the dual method recovers the primal point
as `Aᵀ y + d` and uses a proximal step realized by clamping each coordinate to its
upper bound. The module verifies that this explicit recursion satisfies the dual
proximal-gradient trajectory laws and gives an accelerated version with FISTA momentum.

A second accelerated formulation treats each row halfspace as a separate block.
Its primal point is the sum of the extrapolated blocks plus `d`, and the block
updates are expressed through individual halfspace projections.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

open WithLp (toLp)

noncomputable section

@[expose] public section

namespace EuclideanSpace

section

variable {ι : Type*} [Fintype ι]

/-- The coordinatewise projection of `s` onto the upper box `{z | z_i ≤ b_i}` in
`EuclideanSpace ℝ ι`. -/
def upperBoxClamp (s b : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  toLp 2 (fun i ↦ min (s i) (b i))

end

end EuclideanSpace

section

variable {n p : ℕ}

open EuclideanSpace (upperBoxClamp)



/-- The admissible constant stepsize parameters for the polyhedral projection problem, specialized
to strong-convexity modulus `σ = 1`. -/
abbrev PolyhedralProjectionStepsizeParameter
    (A : Matrix (Fin p) (Fin n) ℝ) :=
  DualBasedProximalGradientDualStepsizeParameter
    (A.toEuclideanLin.toContinuousLinearMap) 1

-- Proof sketch: specialize the Chapter 12.1 lower-bound theorem at `σ = 1`, then simplify the
-- resulting scalar expression `‖A‖² / 1`.
/-- Every admissible polyhedral-projection stepsize parameter satisfies `‖A‖₂,₂² ≤ L`. -/
theorem polyhedral_projection_stepsize_parameter_lower_bound
    (A : Matrix (Fin p) (Fin n) ℝ) (L : PolyhedralProjectionStepsizeParameter A) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ (2 : ℕ) ≤ (L : ℝ) := by
  -- Specialize the Chapter 12.1 lower bound at `σ = 1` and simplify the denominator.
  simpa [dual_based_proximal_gradient_dual_lipschitz_constant_eq] using
    DualBasedProximalGradientDualStepsizeParameter.lower_bound L

/-- If `y ≤ b`, then the residual from clamping `s` above by `b`
has nonpositive product with the feasible displacement from the same clamp to `y`. -/
theorem sub_min_mul_nonpos_of_le_right
    (s y b : ℝ) (hy : y ≤ b) :
    (s - min s b) * (y - min s b) ≤ 0 := by
  -- Split on whether `s` already lies below the upper bound `b`.
  by_cases hs : s ≤ b
  · rw [min_eq_left hs]
    simp
  · have hb : b ≤ s := le_of_not_ge hs
    rw [min_eq_right hb]
    have hs_nonneg : 0 ≤ s - b := sub_nonneg.mpr hb
    have hy_nonpos : y - b ≤ 0 := sub_nonpos.mpr hy
    exact mul_nonpos_of_nonneg_of_nonpos hs_nonneg hy_nonpos

/-- The shared primal point `Aᵀ y + d` attached to the current dual iterate `y`. -/
def polyhedral_projection_primal_point
    (A : Matrix (Fin p) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) :=
  A.transpose.toEuclideanLin y + d

/-- The shared explicit dual update from a primal point `x` and current dual point `y`:
`y - (1 / L) A x + (1 / L) upperBoxClamp (A x - L y) b`. -/
def polyhedral_projection_dual_update
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (L : PosReal) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  y - (1 / L : ℝ) • A.toEuclideanLin x +
    (1 / L : ℝ) • upperBoxClamp (A.toEuclideanLin x - (L : ℝ) • y) b

/-- Given `A`, `b`, `d`, an admissible constant parameter `L ≥ ‖A‖₂,₂²`, and an
initial dual point `y⁰ = y0`, the polyhedral projection DPG method generates the dual iterates
`y^k` by recursively applying the shared primal-point and dual-update formulas. -/
def polyhedral_projection_dpg_dual_iterates
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A)
    (y0 : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => y0
  | k + 1 =>
      let yk := polyhedral_projection_dpg_dual_iterates A b d L y0 k
      polyhedral_projection_dual_update A b L
        (polyhedral_projection_primal_point A d yk) yk

/-- The associated primal iterates `x^k = Aᵀ y^k + d` derived from the DPG dual recursion. -/
def polyhedral_projection_dpg_primal_iterates
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A)
    (y0 : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ polyhedral_projection_primal_point A d
    (polyhedral_projection_dpg_dual_iterates A b d L y0 k)

section

variable
    (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
variable (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p))

/-- The polyhedral projection DPG dual sequence starts from the prescribed initialization
`y⁰ = y0`. -/
theorem polyhedral_projection_dpg_dual_iterates_zero
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_dpg_dual_iterates A b d L y0 0 = y0 := by
  -- The recursion is initialized at the prescribed point `y0`.
  rfl

-- Proof sketch: unfold `polyhedral_projection_dpg_dual_iterates` at `k + 1`; the recursive
-- clause applies the shared dual-update owner to the current iterate `y^k`.
/-- Each successor dual iterate is obtained by evaluating the shared dual update at the current
dual iterate and its associated primal point. -/
theorem polyhedral_projection_dpg_dual_iterates_succ
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_dpg_dual_iterates A b d L y0 (k + 1) =
      polyhedral_projection_dual_update A b L
        (polyhedral_projection_primal_point A d
          (polyhedral_projection_dpg_dual_iterates A b d L y0 k))
        (polyhedral_projection_dpg_dual_iterates A b d L y0 k) := by
  -- Unfold the recursive successor clause once.
  rfl

-- Proof sketch: unfold `polyhedral_projection_dpg_primal_iterates`; by definition `x^k` is the
-- shared primal-point owner evaluated at the current dual iterate `y^k`.
/-- The primal iterates satisfy `x^k = Aᵀ y^k + d`. -/
theorem polyhedral_projection_dpg_primal_iterates_eq
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_dpg_primal_iterates A b d L y0 k =
      A.transpose.toEuclideanLin
          (polyhedral_projection_dpg_dual_iterates A b d L y0 k) + d := by
  -- The primal iterate is defined by applying the shared primal-point formula.
  rfl

/-- The splitting the affine term at the explicit primal point `Aᵀ y + d`
separates the residual inner product from the constant contributions. -/
theorem polyhedral_projection_primal_point_inner_split
    (A : Matrix (Fin p) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x' (A.transpose.toEuclideanLin y) =
      inner ℝ (A.transpose.toEuclideanLin y)
        (x' - polyhedral_projection_primal_point A d y) +
      inner ℝ d (A.transpose.toEuclideanLin y) +
      ‖A.transpose.toEuclideanLin y‖ ^ (2 : ℕ) := by
  let xBar := polyhedral_projection_primal_point A d y
  let a := A.transpose.toEuclideanLin y
  have hxBar : xBar = a + d := by
    change polyhedral_projection_primal_point A d y = A.transpose.toEuclideanLin y + d
    rfl
  -- Split the affine term at the translated point `xBar = Aᵀ y + d`, then expand the inner
  -- product of `xBar` with `Aᵀ y` into its self and data components.
  calc
    inner ℝ x' (A.transpose.toEuclideanLin y)
        = inner ℝ ((x' - xBar : EuclideanSpace ℝ (Fin n)) + xBar) a := by
            congr 1
            abel
    _ = inner ℝ (x' - xBar) a + inner ℝ xBar a := by
      rw [inner_add_left]
    _ = inner ℝ a (x' - xBar) + inner ℝ xBar a := by
      rw [real_inner_comm]
    _ = inner ℝ a (x' - xBar) +
          (inner ℝ a a + inner ℝ d a) := by
      rw [hxBar, inner_add_left]
    _ = inner ℝ a (x' - xBar) +
          (‖a‖ ^ (2 : ℕ) + inner ℝ d a) := by
      rw [real_inner_self_eq_norm_sq]
    _ = inner ℝ a (x' - xBar) + inner ℝ d a + ‖a‖ ^ (2 : ℕ) := by
      ring
    _ = inner ℝ (A.transpose.toEuclideanLin y)
          (x' - polyhedral_projection_primal_point A d y) +
        inner ℝ d (A.transpose.toEuclideanLin y) +
        ‖A.transpose.toEuclideanLin y‖ ^ (2 : ℕ) := by
      rfl

/-- The subtracting the datum `d` from the explicit primal point
`polyhedral_projection_primal_point A d y` recovers the affine term `Aᵀ y`. -/
theorem polyhedral_projection_primal_point_sub_data
    (A : Matrix (Fin p) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_primal_point A d y - d = A.transpose.toEuclideanLin y := by
  -- Expand the explicit primal point and cancel the translated datum.
  ext i
  simp [polyhedral_projection_primal_point]

/-- The affine-minus-quadratic objective is a constant minus
the squared distance to the explicit primal point `Aᵀ y + d`. -/
theorem polyhedral_projection_affine_minus_quadratic_eq_constant_sub_sq_real
    (A : Matrix (Fin p) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x' (A.transpose.toEuclideanLin y) -
        (1 / 2 : ℝ) * ‖(x' - d : EuclideanSpace ℝ (Fin n))‖ ^ (2 : ℕ) =
        (1 / 2 : ℝ) * ‖polyhedral_projection_primal_point A d y‖ ^ (2 : ℕ) -
        (1 / 2 : ℝ) * ‖d‖ ^ (2 : ℕ) -
        (1 / 2 : ℝ) *
          ‖x' - polyhedral_projection_primal_point A d y‖ ^ (2 : ℕ) := by
  let xBar := polyhedral_projection_primal_point A d y
  have hbar : xBar - d = A.transpose.toEuclideanLin y := by
    -- Reuse the explicit primal-point normal form while keeping the proof at the `xBar` center.
    simpa [xBar, polyhedral_projection_primal_point] using
      add_sub_cancel (A.transpose.toEuclideanLin y) d
  have hsplit :
      inner ℝ x' (A.transpose.toEuclideanLin y) =
        inner ℝ (A.transpose.toEuclideanLin y) (x' - xBar) +
          inner ℝ d (A.transpose.toEuclideanLin y) +
          ‖A.transpose.toEuclideanLin y‖ ^ (2 : ℕ) := by
    -- Rewrite the mixed term in the normal form centered at `xBar`.
    simpa [xBar] using
      polyhedral_projection_primal_point_inner_split (A := A) (d := d) y x'
  have hquad :
      (1 / 2 : ℝ) * ‖(x' - d : EuclideanSpace ℝ (Fin n))‖ ^ (2 : ℕ) =
        (1 / 2 : ℝ) * ‖A.transpose.toEuclideanLin y‖ ^ (2 : ℕ) +
          inner ℝ (A.transpose.toEuclideanLin y) (x' - xBar) +
          (1 / 2 : ℝ) * ‖(x' - xBar : EuclideanSpace ℝ (Fin n))‖ ^ (2 : ℕ) := by
    -- Translate the quadratic penalty from `d` to the center `xBar`.
    simpa [xBar, polyhedral_projection_primal_point] using
      quadratic_translate_identity d xBar x'
  have hconst :
      (1 / 2 : ℝ) * ‖xBar‖ ^ (2 : ℕ) =
        (1 / 2 : ℝ) * ‖d‖ ^ (2 : ℕ) +
          inner ℝ d (A.transpose.toEuclideanLin y) +
          (1 / 2 : ℝ) * ‖A.transpose.toEuclideanLin y‖ ^ (2 : ℕ) := by
    -- The constant term is the same translation identity evaluated at the center.
    simpa [xBar, polyhedral_projection_primal_point] using
      quadratic_translate_identity (0 : EuclideanSpace ℝ (Fin n)) d xBar
  -- Route correction: close the completed square from the two explicit normal-form bridges above.
  nlinarith [hsplit, hquad, hconst]

/-- The affine-minus-quadratic objective is a constant minus
the squared distance to the explicit primal point `Aᵀ y + d`. -/
theorem polyhedral_projection_affine_minus_quadratic_eq_constant_sub_sq
    (A : Matrix (Fin p) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p))
    (x' : EuclideanSpace ℝ (Fin n)) :
    ((inner ℝ x' (A.transpose.toEuclideanLin y) : EReal) -
      denoising_data_fidelity d x') =
      (((1 / 2 : ℝ) * ‖polyhedral_projection_primal_point A d y‖ ^ (2 : ℕ) -
          (1 / 2 : ℝ) * ‖d‖ ^ (2 : ℕ) -
          (1 / 2 : ℝ) *
            ‖x' - polyhedral_projection_primal_point A d y‖ ^ (2 : ℕ) : ℝ) :
        EReal) := by
  have hhalf :
      (‖(x' - d : EuclideanSpace ℝ (Fin n))‖ ^ (2 : ℕ) / 2 : ℝ) =
        (1 / 2 : ℝ) * ‖(x' - d : EuclideanSpace ℝ (Fin n))‖ ^ (2 : ℕ) := by
    ring
  -- Convert the EReal-valued objective to the real completed-square identity and coerce back.
  rw [denoising_data_fidelity_apply, hhalf, EReal.coe_sub]
  exact congrArg
    (fun t : ℝ ↦ (t : EReal))
    (polyhedral_projection_affine_minus_quadratic_eq_constant_sub_sq_real
      (A := A) (d := d) y x')

/-- The explicit primal point `Aᵀ y + d` globally maximizes
the affine-minus-quadratic objective. -/
private theorem polyhedral_projection_primal_point_isMaxOn
    (A : Matrix (Fin p) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    IsMaxOn
      (fun x' : EuclideanSpace ℝ (Fin n) ↦
        ((inner ℝ x' (A.toEuclideanLin.adjoint y) : EReal) -
          denoising_data_fidelity d x'))
      Set.univ
      (polyhedral_projection_primal_point A d y) := by
  let xBar := polyhedral_projection_primal_point A d y
  -- Rewrite the adjoint once into the stable transpose normal form used by the completed square.
  have hadj : A.toEuclideanLin.adjoint y = A.transpose.toEuclideanLin y := by
    have hlin : A.toEuclideanLin.adjoint = A.transpose.toEuclideanLin := by
      simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
    simpa using
      congrArg
        (fun T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦ T y)
        hlin
  -- Route correction: use `isMaxOn_univ_iff` instead of manually expanding filter/set syntax.
  rw [isMaxOn_univ_iff]
  intro x'
  have hxObjective :
      ((inner ℝ x' (A.toEuclideanLin.adjoint y) : EReal) -
          denoising_data_fidelity d x') =
        (((1 / 2 : ℝ) * ‖xBar‖ ^ (2 : ℕ) -
            (1 / 2 : ℝ) * ‖d‖ ^ (2 : ℕ) -
            (1 / 2 : ℝ) * ‖(x' - xBar : EuclideanSpace ℝ (Fin n))‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    -- Rewrite the objective at `x'` into the constant-minus-square normal form.
    simpa [xBar, hadj] using
      (polyhedral_projection_affine_minus_quadratic_eq_constant_sub_sq
        (A := A) (d := d) y x')
  have hcenterObjective :
      ((inner ℝ xBar (A.toEuclideanLin.adjoint y) : EReal) -
          denoising_data_fidelity d xBar) =
        (((1 / 2 : ℝ) * ‖xBar‖ ^ (2 : ℕ) -
            (1 / 2 : ℝ) * ‖d‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    -- At the center `xBar`, the residual squared norm vanishes.
    simpa [xBar, hadj] using
      (polyhedral_projection_affine_minus_quadratic_eq_constant_sub_sq
        (A := A) (d := d) y xBar)
  have hresidualNonneg : 0 ≤ (1 / 2 : ℝ) * ‖(x' - xBar : EuclideanSpace ℝ (Fin n))‖ ^ (2 : ℕ) := by
    positivity
  -- Compare the centered formulas; maximality is exactly nonnegativity of the residual square.
  rw [hxObjective, hcenterObjective]
  exact EReal.coe_le_coe_iff.mpr (by nlinarith)

/-- The explicit primal point `Aᵀ y + d` belongs to the argmax set for the quadratic projection
objective. -/
theorem polyhedral_projection_primal_point_mem_argmax
    (A : Matrix (Fin p) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_primal_point A d y ∈
      dual_proximal_gradient_primal_x_argmax
        (denoising_data_fidelity d) A.toEuclideanLin y := by
  -- Unfold the Chapter 12 argmax owner and reuse the centered maximality theorem.
  rw [mem_dual_proximal_gradient_primal_x_argmax_iff]
  simpa using polyhedral_projection_primal_point_isMaxOn (A := A) (d := d) y

/-- The the upper box `{z | z_i ≤ b_i}` is convex. -/
theorem polyhedral_projection_upper_box_convex
    (b : EuclideanSpace ℝ (Fin p)) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i} := by
  -- Check the convex inequality coordinatewise against the common upper bound `b`.
  intro x hx y hy a c ha hc hac i
  calc
    (a • x + c • y) i = a * x i + c * y i := by simp
    _ ≤ a * b i + c * b i := by
      gcongr
      · exact hx i
      · exact hy i
    _ = b i := by
      calc
        a * b i + c * b i = (a + c) * b i := by ring
        _ = b i := by rw [hac, one_mul]

/-- The `upperBoxClamp s b` is the projection of `s` onto the upper box
`{z | z_i ≤ b_i}`. -/
theorem upperBoxClamp_mem_projection_mapping_upper_box
    (s : EuclideanSpace ℝ (Fin p)) :
    upperBoxClamp s b ∈
      P[{z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}] s := by
  -- Use the Chapter 6 variational characterization of projections onto convex sets.
  have hclamp_mem :
      upperBoxClamp s b ∈ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i} := by
    intro i
    simpa [EuclideanSpace.upperBoxClamp] using (min_le_right (s i) (b i))
  refine
    (mem_projection_mapping_iff_inner_le_zero
      {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}
      (polyhedral_projection_upper_box_convex (b := b))
      s hclamp_mem).2 ?_
  intro y hy
  -- Rewrite the Euclidean inner product as a finite sum of coordinatewise scalar products.
  have hcoord :
      ∀ i : Fin p,
        inner ℝ (s i - upperBoxClamp s b i) (y i - upperBoxClamp s b i) ≤ 0 := by
    intro i
    have hmul :
        (s i - min (s i) (b i)) * (y i - min (s i) (b i)) ≤ 0 :=
      sub_min_mul_nonpos_of_le_right (s i) (y i) (b i) (hy i)
    have hinner :
        inner ℝ (s i - upperBoxClamp s b i) (y i - upperBoxClamp s b i) =
          (s i - min (s i) (b i)) * (y i - min (s i) (b i)) := by
      simpa [EuclideanSpace.upperBoxClamp] using
        (RCLike.inner_apply'
          (s i - min (s i) (b i))
          (y i - min (s i) (b i)) :
          inner ℝ (s i - min (s i) (b i)) (y i - min (s i) (b i)) =
            (s i - min (s i) (b i)) * (y i - min (s i) (b i)))
    rw [hinner]
    exact hmul
  calc
    inner ℝ (s - upperBoxClamp s b) (y - upperBoxClamp s b)
        = ∑ i : Fin p,
            inner ℝ (s i - upperBoxClamp s b i) (y i - upperBoxClamp s b i) := by
            simp [PiLp.inner_apply]
    _ ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro i hi
      exact hcoord i

/-- The positive scaling does not change the indicator of the upper box
`{z : EuclideanSpace ℝ (Fin p) | ∀ i, z i ≤ b i}`. -/
theorem polyhedral_projection_smul_extendedIndicator_upper_box_eq :
    (((L : EReal) • δ_ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}) :
      EuclideanSpace ℝ (Fin p) → EReal) =
      δ_ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i} := by
  -- The indicator takes only the values `0` and `⊤`, and positive scaling fixes both of them.
  funext z
  by_cases hz : z ∈ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}
  · simp [extendedIndicator, hz, Pi.smul_apply, smul_eq_mul]
  · simp [extendedIndicator, hz, Pi.smul_apply, smul_eq_mul,
      EReal.coe_mul_top_of_pos (L : PosReal).2]

/-- The the clipped point `upperBoxClamp (A x - L y) b` is a proximal
point of the scaled upper-box indicator at `A x - L y`. -/
theorem polyhedral_projection_clipped_point_mem_scaled_indicator_prox
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    upperBoxClamp (A.toEuclideanLin x - (L : ℝ) • y) b ∈
      prox (((L : EReal) • δ_ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}))
        (A.toEuclideanLin x - (L : ℝ) • y) := by
  -- Reduce the scaled indicator to the unscaled indicator, then use projection membership.
  have hbox_nonempty :
      ({z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i} :
        Set (EuclideanSpace ℝ (Fin p))).Nonempty := by
    refine ⟨b, ?_⟩
    intro i
    show (b i : ℝ) ≤ b i
    exact le_rfl
  have hproj :
      upperBoxClamp (A.toEuclideanLin x - (L : ℝ) • y) b ∈
        P[{z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}]
          (A.toEuclideanLin x - (L : ℝ) • y) := by
    simpa using
      upperBoxClamp_mem_projection_mapping_upper_box
        (b := b)
        (A.toEuclideanLin x - (L : ℝ) • y)
  have hproxMem :
      upperBoxClamp (A.toEuclideanLin x - (L : ℝ) • y) b ∈
        prox[extendedIndicator {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}]
          (A.toEuclideanLin x - (L : ℝ) • y) := by
    rw [prox_extendedIndicator_eq_projection_mapping
      {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i} hbox_nonempty]
    exact hproj
  rw [polyhedral_projection_smul_extendedIndicator_upper_box_eq (b := b) (L := L)]
  simpa using hproxMem

/-- The explicit clipped dual update realizes the primal proximal update for the indicator of the
upper box `{z | z ≤ b}`. -/
theorem polyhedral_projection_dual_update_mem_y_step
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_dual_update A b L x y ∈
      dual_proximal_gradient_primal_y_step
        (δ_ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}) A.toEuclideanLin x y L := by
  -- Package the explicit clipped point as the witness required by the Chapter 12 step owner.
  rw [mem_dual_proximal_gradient_primal_y_step_iff]
  refine ⟨upperBoxClamp (A.toEuclideanLin x - (L : ℝ) • y) b, ?_, ?_⟩
  · exact polyhedral_projection_clipped_point_mem_scaled_indicator_prox
      (A := A) (b := b) (L := L) x y
  · simp [polyhedral_projection_dual_update]

-- Proof sketch: combine `polyhedral_projection_dpg_dual_iterates_succ` with
-- the explicit dual-update definition, then rewrite the primal point through
-- `polyhedral_projection_dpg_primal_iterates_eq`.
/-- The dual iterates satisfy the upper-box projection update
`y^(k+1) = y^k - (1 / L) A x^k + (1 / L) upperBoxClamp (A x^k - L y^k) b`. -/
theorem polyhedral_projection_dpg_dual_iterates_update
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_dpg_dual_iterates A b d L y0 (k + 1) =
      polyhedral_projection_dpg_dual_iterates A b d L y0 k -
        (1 / L : ℝ) • A.toEuclideanLin (polyhedral_projection_dpg_primal_iterates A b d L y0 k) +
        (1 / L : ℝ) •
          upperBoxClamp
            (A.toEuclideanLin (polyhedral_projection_dpg_primal_iterates A b d L y0 k) -
              (L : ℝ) • polyhedral_projection_dpg_dual_iterates A b d L y0 k)
            b := by
  -- Unfold the successor iterate and rewrite the shared primal point as `x^k`.
  rw [polyhedral_projection_dpg_dual_iterates_succ, polyhedral_projection_dpg_primal_iterates_eq]
  rfl

/-- Each primal iterate `x^k` lies in the primal argmax set determined by the current dual iterate
`y^k`. -/
theorem polyhedral_projection_dpg_primal_iterates_mem_argmax
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_dpg_primal_iterates A b d L y0 k ∈
      dual_proximal_gradient_primal_x_argmax
        (denoising_data_fidelity d) A.toEuclideanLin
        (polyhedral_projection_dpg_dual_iterates A b d L y0 k) := by
  -- Rewrite `x^k` to the explicit primal point and reuse the pointwise argmax proof.
  simpa [polyhedral_projection_dpg_primal_iterates_eq] using!
    polyhedral_projection_primal_point_mem_argmax
      (A := A) (d := d)
      (polyhedral_projection_dpg_dual_iterates A b d L y0 k)

/-- Each successor dual iterate belongs to the primal proximal-update set based at the current pair
`(x^k, y^k)`. -/
theorem polyhedral_projection_dpg_dual_iterates_mem_y_step
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_dpg_dual_iterates A b d L y0 (k + 1) ∈
      dual_proximal_gradient_primal_y_step
        (δ_ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i}) A.toEuclideanLin
        (polyhedral_projection_dpg_primal_iterates A b d L y0 k)
        (polyhedral_projection_dpg_dual_iterates A b d L y0 k) L := by
  -- Rewrite the successor iterate to the explicit dual-update owner and reuse the step-(b) proof.
  rw [polyhedral_projection_dpg_dual_iterates_succ]
  simpa [polyhedral_projection_dpg_primal_iterates_eq] using!
    polyhedral_projection_dual_update_mem_y_step
      (A := A) (b := b) (L := L)
      (polyhedral_projection_dpg_primal_iterates A b d L y0 k)
      (polyhedral_projection_dpg_dual_iterates A b d L y0 k)

/-- The explicit polyhedral projection recursion is a dual proximal-gradient primal trajectory for
the quadratic objective and the upper-box indicator. -/
theorem polyhedral_projection_dpg_is_dual_proximal_gradient_primal_trajectory
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    is_dual_proximal_gradient_primal_trajectory
      (denoising_data_fidelity d)
      (δ_ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i})
      A.toEuclideanLin
      L
      y0
      (polyhedral_projection_dpg_primal_iterates A b d L y0)
      (polyhedral_projection_dpg_dual_iterates A b d L y0) := by
  -- Assemble the initialization, step-(a), and step-(b) owner theorems.
  refine ⟨?_, ?_, ?_⟩
  · exact polyhedral_projection_dpg_dual_iterates_zero A b d L y0
  · intro k
    exact polyhedral_projection_dpg_primal_iterates_mem_argmax A b d L y0 k
  · intro k
    exact polyhedral_projection_dpg_dual_iterates_mem_y_step A b d L y0 k

end

section

/-- The current dual iterate, extrapolated dual iterate, and momentum at each
index of the fast dual proximal-gradient iteration for polyhedral projection. -/
private def polyhedral_projection_fdpg_state
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) × ℝ
  | 0 => (y0, y0, 1)
  | k + 1 =>
      let state := polyhedral_projection_fdpg_state A b d L y0 k
      let u := polyhedral_projection_primal_point A d state.2.1
      let yNext := polyhedral_projection_dual_update A b L u state.2.1
      let tNext := fista_momentum_update state.2.2
      (yNext, fista_extrapolated_point ⟨state.1, yNext, state.2.2⟩, tNext)

/-- The dual iterates of fast dual proximal gradient for minimizing
`(1 / 2) ‖x - d‖^2` subject to `A x ≤ b`. Given a positive stepsize parameter
`L ≥ ‖A‖₂,₂²`, the iteration starts at `y⁰ = w⁰ = y0` and `t₀ = 1`. It uses
`u^k = Aᵀ w^k + d` and the clipped update
`y^(k+1) = w^k - (1 / L) A u^k + (1 / L) min {A u^k - L w^k, b}`, where the
minimum is coordinatewise. The momentum update is `t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`
and the extrapolation is `w^(k+1) = y^(k+1) + ((t_k - 1) / t_(k+1)) (y^(k+1) - y^k)`.
In particular, `w¹ = y¹` and the same extrapolation at index `k + 1` gives
`w^(k+2) = y^(k+2) + ((t_(k+1) - 1) / t_(k+2)) (y^(k+2) - y^(k+1))`. -/
@[no_expose]
def polyhedral_projection_fdpg_y
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) :=
  fun k ↦ (polyhedral_projection_fdpg_state A b d L y0 k).1

/-- The extrapolated dual iterates `w^k` drive the affine primal step and the
clipped dual step of fast dual proximal gradient for polyhedral projection. -/
@[no_expose]
def polyhedral_projection_fdpg_w
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin p) :=
  fun k ↦ (polyhedral_projection_fdpg_state A b d L y0 k).2.1

/-- The auxiliary primal sequence `u^k = Aᵀ w^k + d` derived from the FDPG iterates. -/
def polyhedral_projection_fdpg_u
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  fun k ↦ polyhedral_projection_primal_point A d (polyhedral_projection_fdpg_w A b d L y0 k)

private theorem polyhedral_projection_fdpg_state_momentum_eq
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    (polyhedral_projection_fdpg_state A b d L y0 k).2.2 = fista_momentum_sequence k := by
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      simp [polyhedral_projection_fdpg_state, fista_momentum_sequence_succ, ih]

/-- The FDPG dual sequence starts at the prescribed initial point `y⁰ = y0`. -/
theorem polyhedral_projection_fdpg_y_zero
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_fdpg_y A b d L y0 0 = y0 := by
  rfl

/-- The extrapolated FDPG sequence satisfies `w⁰ = y0`. -/
theorem polyhedral_projection_fdpg_w_zero
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_fdpg_w A b d L y0 0 = y0 := by
  rfl

/-- At every iteration `k`, the auxiliary primal point is `u^k = Aᵀ w^k + d`. -/
theorem polyhedral_projection_fdpg_u_eq
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_fdpg_u A b d L y0 k =
      A.transpose.toEuclideanLin (polyhedral_projection_fdpg_w A b d L y0 k) + d :=
  rfl

/-- At every iteration `k`, the next dual iterate is the clipped dual update
applied to the auxiliary primal point `u^k` and extrapolated dual iterate `w^k`. -/
theorem polyhedral_projection_fdpg_y_succ
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_fdpg_y A b d L y0 (k + 1) =
      polyhedral_projection_dual_update A b L
        (polyhedral_projection_fdpg_u A b d L y0 k)
        (polyhedral_projection_fdpg_w A b d L y0 k) := by
  rfl

/-- The extrapolated dual iterates satisfy
`w^(k+1) = y^(k+1) + ((t_k - 1) / t_(k+1)) (y^(k+1) - y^k)`,
where `t_k` is the FISTA momentum sequence. -/
theorem polyhedral_projection_fdpg_w_succ
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_fdpg_w A b d L y0 (k + 1) =
      polyhedral_projection_fdpg_y A b d L y0 (k + 1) +
        ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
          (polyhedral_projection_fdpg_y A b d L y0 (k + 1) -
            polyhedral_projection_fdpg_y A b d L y0 k) := by
  simp only [polyhedral_projection_fdpg_w, polyhedral_projection_fdpg_y,
    polyhedral_projection_fdpg_state, fista_extrapolated_point_eq]
  rw [polyhedral_projection_fdpg_state_momentum_eq A b d L y0 k, ← fista_momentum_sequence_succ]

/-- The first extrapolated iterate satisfies `w¹ = y¹`. -/
theorem polyhedral_projection_fdpg_w_one
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    polyhedral_projection_fdpg_w A b d L y0 1 =
      polyhedral_projection_fdpg_y A b d L y0 1 :=
  by
    simpa using polyhedral_projection_fdpg_w_succ A b d L y0 0

/-- The extrapolated dual iterates satisfy the shifted recursion
`w^(k+2) = y^(k+2) + ((t_(k+1) - 1) / t_(k+2)) (y^(k+2) - y^(k+1))`,
where `t_k` is the FISTA momentum sequence. -/
theorem polyhedral_projection_fdpg_w_succ_succ
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    polyhedral_projection_fdpg_w A b d L y0 (k + 2) =
      polyhedral_projection_fdpg_y A b d L y0 (k + 2) +
        ((fista_momentum_sequence (k + 1) - 1) / fista_momentum_sequence (k + 2)) •
          (polyhedral_projection_fdpg_y A b d L y0 (k + 2) -
            polyhedral_projection_fdpg_y A b d L y0 (k + 1)) :=
  by
    simpa [Nat.add_assoc] using polyhedral_projection_fdpg_w_succ A b d L y0 (k + 1)

/-- The explicit sequence for polyhedral projection satisfies the fast dual
proximal-gradient primal trajectory laws for quadratic fidelity, the upper-box indicator,
strong-convexity modulus one, and the FISTA momentum sequence. -/
theorem polyhedral_projection_fdpg_isFastDualProximalGradientPrimalTrajectory
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    IsFastDualProximalGradientPrimalTrajectory
      (denoising_data_fidelity d)
      (δ_ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i})
      A.toEuclideanLin
      (1 : PosReal)
      L
      y0
      (polyhedral_projection_fdpg_u A b d L y0)
      (polyhedral_projection_fdpg_y A b d L y0)
      (polyhedral_projection_fdpg_w A b d L y0)
      fista_momentum_sequence := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact polyhedral_projection_fdpg_y_zero A b d L y0
  · exact polyhedral_projection_fdpg_w_zero A b d L y0
  · exact fista_momentum_sequence_zero
  · intro k
    simpa [polyhedral_projection_fdpg_u] using
      polyhedral_projection_primal_point_mem_argmax
        A d (polyhedral_projection_fdpg_w A b d L y0 k)
  · intro k
    simpa [polyhedral_projection_fdpg_y_succ] using
      polyhedral_projection_dual_update_mem_y_step
        A b L
        (polyhedral_projection_fdpg_u A b d L y0 k)
        (polyhedral_projection_fdpg_w A b d L y0 k)
  · intro k
    exact fista_momentum_sequence_succ k
  · intro k
    exact polyhedral_projection_fdpg_w_succ A b d L y0 k

/-- The constructed polyhedral projection iterates form a fast dual proximal-gradient
primal trajectory for quadratic fidelity and the upper-box indicator. -/
instance instPolyhedralProjectionFDPGIsFastDualProximalGradientPrimalTrajectory
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    IsFastDualProximalGradientPrimalTrajectory
      (denoising_data_fidelity d)
      (δ_ {z : EuclideanSpace ℝ (Fin p) | ∀ i : Fin p, z i ≤ b i})
      A.toEuclideanLin
      (1 : PosReal)
      L
      y0
      (polyhedral_projection_fdpg_u A b d L y0)
      (polyhedral_projection_fdpg_y A b d L y0)
      (polyhedral_projection_fdpg_w A b d L y0)
      fista_momentum_sequence :=
  polyhedral_projection_fdpg_isFastDualProximalGradientPrimalTrajectory A b d L y0

end

end

section

open scoped BigOperators

variable {n p : ℕ}

/-- The second-version fast dual proximal-gradient sequence for the row halfspaces
`C_i = {x | ⟪a_i, x⟫ ≤ b_i}` of `A x ≤ b`, with each row halfspace nonempty and
initialization `w⁰ = y⁰ = y0 ∈ (ℝ^n)^p`. The constant stepsize `L` is positive and
at least the squared operator norm of block duplication. This gives `p ≤ L` when
`EuclideanSpace ℝ (Fin n)` is nontrivial. -/
def polyhedral_projection_second_fdpg_y
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n)) :
    ℕ → Fin p → EuclideanSpace ℝ (Fin n) :=
  finite_intersection_fdpg_y
    (polyhedral_projection_halfspace A b)
    hC_nonempty
    (polyhedral_projection_halfspace_isClosed A b)
    (polyhedral_projection_halfspace_convex A b)
    L d y0

/-- The second-FDPG extrapolated block sequence `w^k`. -/
def polyhedral_projection_second_fdpg_w
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n)) :
    ℕ → Fin p → EuclideanSpace ℝ (Fin n) :=
  finite_intersection_fdpg_w
    (polyhedral_projection_halfspace A b)
    hC_nonempty
    (polyhedral_projection_halfspace_isClosed A b)
    (polyhedral_projection_halfspace_convex A b)
    L d y0

/-- The auxiliary primal sequence `u^k = ∑ i, w_i^k + d` derived from the second FDPG iterates. -/
def polyhedral_projection_second_fdpg_u
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  finite_intersection_fdpg_u
    (polyhedral_projection_halfspace A b)
    hC_nonempty
    (polyhedral_projection_halfspace_isClosed A b)
    (polyhedral_projection_halfspace_convex A b)
    L d y0

section

variable (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
variable (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
variable (d : EuclideanSpace ℝ (Fin n))
variable (L : DualBasedProximalGradientDualStepsizeParameter
  (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
variable (y0 : Fin p → EuclideanSpace ℝ (Fin n))

private theorem polyhedral_projection_second_fdpg_cancel
    (u w : EuclideanSpace ℝ (Fin n)) (hL0 : (L : ℝ) ≠ 0) :
    w - (1 / L : ℝ) • u + (1 / L : ℝ) • (u - (L : ℝ) • w) = 0 := by
  have hL : (1 / (L : ℝ)) * (L : ℝ) = 1 := by
    field_simp [hL0]
  calc
    w - (1 / L : ℝ) • u + (1 / L : ℝ) • (u - (L : ℝ) • w) =
        w - (1 / L : ℝ) • u +
          ((1 / L : ℝ) • u - (((1 / (L : ℝ)) * (L : ℝ)) • w)) := by
            rw [smul_sub, smul_smul]
    _ = w - (1 / L : ℝ) • u + ((1 / L : ℝ) • u - w) := by
      rw [hL]
      simp
    _ = 0 := by
      abel_nf

/-- The second-FDPG dual sequence starts from the prescribed initialization `y⁰ = y0`. -/
@[simp] theorem polyhedral_projection_second_fdpg_y_zero
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n)) :
    polyhedral_projection_second_fdpg_y A b hC_nonempty d L y0 0 = y0 :=
  finite_intersection_fdpg_y_zero
    (polyhedral_projection_halfspace A b)
    hC_nonempty
    (polyhedral_projection_halfspace_isClosed A b)
    (polyhedral_projection_halfspace_convex A b)
    L d y0

/-- The second-FDPG extrapolated sequence starts from `w⁰ = y⁰ = y0`. -/
@[simp] theorem polyhedral_projection_second_fdpg_w_zero
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n)) :
    polyhedral_projection_second_fdpg_w A b hC_nonempty d L y0 0 = y0 :=
  finite_intersection_fdpg_w_zero
    (polyhedral_projection_halfspace A b)
    hC_nonempty
    (polyhedral_projection_halfspace_isClosed A b)
    (polyhedral_projection_halfspace_convex A b)
    L d y0

/-- At each iteration `k`, the auxiliary point is the sum of the extrapolated blocks
plus the offset, `u^k = ∑ i, w_i^k + d`. -/
theorem polyhedral_projection_second_fdpg_u_eq
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    polyhedral_projection_second_fdpg_u A b hC_nonempty d L y0 k =
      (∑ i : Fin p, polyhedral_projection_second_fdpg_w A b hC_nonempty d L y0 k i) + d :=
  finite_intersection_fdpg_u_eq
    (polyhedral_projection_halfspace A b)
    hC_nonempty
    (polyhedral_projection_halfspace_isClosed A b)
    (polyhedral_projection_halfspace_convex A b)
    L d y0 k

/-- Each successor dual block vector is the finite-intersection projection update on the row
halfspaces, evaluated at the primal point `u^k` and the extrapolated vector `w^k`. -/
theorem polyhedral_projection_second_fdpg_y_succ
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    polyhedral_projection_second_fdpg_y A b hC_nonempty d L y0 (k + 1) =
      finite_intersection_projection_dual_update
        (polyhedral_projection_halfspace A b)
        hC_nonempty
        (polyhedral_projection_halfspace_isClosed A b)
        (polyhedral_projection_halfspace_convex A b)
        L
        (polyhedral_projection_second_fdpg_u A b hC_nonempty d L y0 k)
        (polyhedral_projection_second_fdpg_w A b hC_nonempty d L y0 k) :=
  finite_intersection_fdpg_y_succ
    (polyhedral_projection_halfspace A b)
    hC_nonempty
    (polyhedral_projection_halfspace_isClosed A b)
    (polyhedral_projection_halfspace_convex A b)
    L d y0 k

/-- For a nonzero row normal `a_i`, the successor block is a negative multiple of `a_i`.
The coefficient is the positive part of the row violation at `u^k - L • w_i^k` divided
by `L * ‖a_i‖²`. -/
theorem polyhedral_projection_second_fdpg_y_succ_apply
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin p) (ha : polyhedral_projection_halfspace_normal A i ≠ 0) :
    polyhedral_projection_second_fdpg_y A b hC_nonempty d L y0 (k + 1) i =
      -((max
            (inner ℝ
              (polyhedral_projection_halfspace_normal A i)
              (polyhedral_projection_second_fdpg_u A b hC_nonempty d L y0 k -
                (L : ℝ) • polyhedral_projection_second_fdpg_w A b hC_nonempty d L y0 k i) -
              b i)
            0) /
          ((L : ℝ) * ‖polyhedral_projection_halfspace_normal A i‖ ^ (2 : ℕ))) •
        polyhedral_projection_halfspace_normal A i := by
  set u := polyhedral_projection_second_fdpg_u A b hC_nonempty d L y0 k
  set w := polyhedral_projection_second_fdpg_w A b hC_nonempty d L y0 k i
  set a := polyhedral_projection_halfspace_normal A i
  set t : ℝ := inner ℝ a (u - (L : ℝ) • w) - b i
  have ha0 : a ≠ 0 := by
    simpa [a] using ha
  have hproj :
      projectionPoint (polyhedral_projection_halfspace A b i) (hC_nonempty i)
        (polyhedral_projection_halfspace_isClosed A b i)
        (polyhedral_projection_halfspace_convex A b i) (u - (L : ℝ) • w) =
        (u - (L : ℝ) • w) - ((t⁺ / ‖a‖ ^ (2 : ℕ)) • a) := by
    have hCi_eq :
        polyhedral_projection_halfspace_nonempty_of_normal_ne_zero A b i ha0 =
          hC_nonempty i := by
      apply Subsingleton.elim
    cases hCi_eq
    simpa [a, t, u, w] using
      polyhedral_projection_halfspace_projectionPoint_eq
        A b i (u - (L : ℝ) • w) ha0
  have hL0 : (L : ℝ) ≠ 0 := by
    exact (PosReal.coe_pos (L : PosReal)).ne'
  have hnorm : ‖a‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha0)
  have hcancel :
      w - (1 / L : ℝ) • u + (1 / L : ℝ) • (u - (L : ℝ) • w) =
        (0 : EuclideanSpace ℝ (Fin n)) := by
    simpa using polyhedral_projection_second_fdpg_cancel L u w hL0
  have hscalar :
      (1 / (L : ℝ)) * (t⁺ / ‖a‖ ^ (2 : ℕ)) =
        t⁺ / ((L : ℝ) * ‖a‖ ^ (2 : ℕ)) := by
    field_simp [hL0, hnorm]
  rw [polyhedral_projection_second_fdpg_y_succ, finite_intersection_projection_dual_update_apply]
  have hmain :
      w - (1 / L : ℝ) • u +
        (1 / L : ℝ) •
          projectionPoint (polyhedral_projection_halfspace A b i) (hC_nonempty i)
            (polyhedral_projection_halfspace_isClosed A b i)
            (polyhedral_projection_halfspace_convex A b i) (u - (L : ℝ) • w) =
        -((max t 0 / ((L : ℝ) * ‖a‖ ^ (2 : ℕ))) • a) := by
    rw [hproj]
    calc
      w - (1 / L : ℝ) • u +
          (1 / L : ℝ) • ((u - (L : ℝ) • w) - ((t⁺ / ‖a‖ ^ (2 : ℕ)) • a)) =
        (w - (1 / L : ℝ) • u + (1 / L : ℝ) • (u - (L : ℝ) • w)) -
          (1 / L : ℝ) • ((t⁺ / ‖a‖ ^ (2 : ℕ)) • a) := by
            simp [sub_eq_add_neg, add_assoc, add_left_comm]
      _ = -((1 / L : ℝ) • ((t⁺ / ‖a‖ ^ (2 : ℕ)) • a)) := by
        rw [hcancel, zero_sub]
      _ = -(((1 / (L : ℝ)) * (t⁺ / ‖a‖ ^ (2 : ℕ))) • a) := by
        simp [smul_smul]
      _ = -((t⁺ / ((L : ℝ) * ‖a‖ ^ (2 : ℕ))) • a) := by
        rw [hscalar]
      _ = -((max t 0 / ((L : ℝ) * ‖a‖ ^ (2 : ℕ))) • a) := by
        rfl
  simpa [u, w, a, t] using hmain

/-- If the `i`th row normal vanishes, then the corresponding halfspace is all of `ℝ^n`, so the
successor block collapses to `0`. -/
theorem polyhedral_projection_second_fdpg_y_succ_apply_of_zero
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (i : Fin p) (ha : polyhedral_projection_halfspace_normal A i = 0) :
    polyhedral_projection_second_fdpg_y A b hC_nonempty d L y0 (k + 1) i = 0 := by
  set u := polyhedral_projection_second_fdpg_u A b hC_nonempty d L y0 k
  set w := polyhedral_projection_second_fdpg_w A b hC_nonempty d L y0 k i
  have hbi : 0 ≤ b i := by
    rcases hC_nonempty i with ⟨z, hz⟩
    rw [polyhedral_projection_halfspace, mem_halfSpace_iff] at hz
    simpa [ha] using hz
  have hx_mem : u - (L : ℝ) • w ∈ polyhedral_projection_halfspace A b i := by
    rw [polyhedral_projection_halfspace, mem_halfSpace_iff]
    simpa [ha] using hbi
  have hproj :
      projectionPoint (polyhedral_projection_halfspace A b i) (hC_nonempty i)
        (polyhedral_projection_halfspace_isClosed A b i)
        (polyhedral_projection_halfspace_convex A b i) (u - (L : ℝ) • w) =
        u - (L : ℝ) • w := by
    exact
      projectionPoint_eq_self_of_mem
        (polyhedral_projection_halfspace A b i)
        (hC_nonempty i)
        (polyhedral_projection_halfspace_isClosed A b i)
        (polyhedral_projection_halfspace_convex A b i)
        hx_mem
  have hL0 : (L : ℝ) ≠ 0 := by
    exact (PosReal.coe_pos (L : PosReal)).ne'
  have hcancel :
      w - (1 / L : ℝ) • u + (1 / L : ℝ) • (u - (L : ℝ) • w) =
        (0 : EuclideanSpace ℝ (Fin n)) := by
    simpa using polyhedral_projection_second_fdpg_cancel L u w hL0
  rw [polyhedral_projection_second_fdpg_y_succ, finite_intersection_projection_dual_update_apply]
  have hmain :
      w - (1 / L : ℝ) • u +
        (1 / L : ℝ) •
          projectionPoint (polyhedral_projection_halfspace A b i) (hC_nonempty i)
            (polyhedral_projection_halfspace_isClosed A b i)
            (polyhedral_projection_halfspace_convex A b i) (u - (L : ℝ) • w) =
        0 := by
    rw [hproj]
    exact hcancel
  simpa [u, w] using hmain

/-- The first extrapolated iterate satisfies `w¹ = y¹`. -/
theorem polyhedral_projection_second_fdpg_w_one
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n)) :
    polyhedral_projection_second_fdpg_w A b hC_nonempty d L y0 1 =
      polyhedral_projection_second_fdpg_y A b hC_nonempty d L y0 1 := by
  simpa [polyhedral_projection_second_fdpg_w, polyhedral_projection_second_fdpg_y] using
    finite_intersection_fdpg_w_one
      (polyhedral_projection_halfspace A b)
      hC_nonempty
      (polyhedral_projection_halfspace_isClosed A b)
      (polyhedral_projection_halfspace_convex A b)
      L d y0

/-- For every `k`, the later extrapolated iterates satisfy the FISTA extrapolation recurrence
`w^(k+2) = y^(k+2) + (((t_(k+1) - 1) / t_(k+2)) • (y^(k+2) - y^(k+1)))`. -/
theorem polyhedral_projection_second_fdpg_w_succ_succ
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (hC_nonempty : ∀ i, (polyhedral_projection_halfspace A b i).Nonempty)
    (d : EuclideanSpace ℝ (Fin n))
    (L : DualBasedProximalGradientDualStepsizeParameter
      (dual_block_duplication (EuclideanSpace ℝ (Fin n)) p) 1)
    (y0 : Fin p → EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    polyhedral_projection_second_fdpg_w A b hC_nonempty d L y0 (k + 2) =
      polyhedral_projection_second_fdpg_y A b hC_nonempty d L y0 (k + 2) +
        ((fista_momentum_sequence (k + 1) - 1) / fista_momentum_sequence (k + 2)) •
          (polyhedral_projection_second_fdpg_y A b hC_nonempty d L y0 (k + 2) -
            polyhedral_projection_second_fdpg_y A b hC_nonempty d L y0 (k + 1)) := by
  simpa [polyhedral_projection_second_fdpg_w, polyhedral_projection_second_fdpg_y] using
    finite_intersection_fdpg_w_succ_succ
      (polyhedral_projection_halfspace A b)
      hC_nonempty
      (polyhedral_projection_halfspace_isClosed A b)
      (polyhedral_projection_halfspace_convex A b)
      L d y0 k

end

end
