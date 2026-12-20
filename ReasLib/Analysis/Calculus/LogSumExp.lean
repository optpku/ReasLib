/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Softmax
public import ReasLib.Analysis.Convex.MulLog
public import ReasLib.Analysis.Convex.Conjugate.LogSumExp
public import ReasLib.Analysis.Convex.LogSumExp
public import ReasLib.Analysis.Calculus.LSmooth
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivatives and smoothness of log-sum-exp

In positive dimension, the Euclidean gradient of real log-sum-exp is the
softmax vector. A logarithmic inequality on the softmax coordinates gives
`1`-cocoercivity and hence a `1`-Lipschitz gradient. The resulting global
`1`-smoothness theorem also covers the zero-dimensional case.

The positive-temperature potential `η μ` is differentiable, and its gradient
is unchanged by a common shift of the coordinates. In particular, the
gradient can be evaluated after subtracting the largest coordinate.
-/

@[expose] public section

open scoped BigOperators Gradient

noncomputable section

variable {n : ℕ}

/-- The normalized exponential coordinates of `x`, viewed as a vector in Euclidean `ℝ^n`. -/
abbrev softmaxVec (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (softmax_point x.ofLp)

/-- The coordinates of the Euclidean softmax vector are the normalized exponential coordinates. -/
@[simp] theorem softmaxVec_ofLp (x : EuclideanSpace ℝ (Fin n)) :
    (softmaxVec x).ofLp = softmax_point x.ofLp :=
  rfl

/-- Applying the Euclidean dual of `softmaxVec x` is the softmax
coordinate pairing. -/
private theorem softmaxVec_toDual_apply
    (x v : EuclideanSpace ℝ (Fin n)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (softmaxVec x)) v =
      ∑ i, softmax_point x.ofLp i * v.ofLp i := by
  -- Identify the dual application with the Euclidean inner product, then expand coordinates.
  rw [InnerProductSpace.toDual_apply_eq_toDualMap_apply]
  rw [InnerProductSpace.toDualMap_apply_apply]
  simpa [softmaxVec, dotProduct, mul_comm] using
    (EuclideanSpace.inner_eq_star_dotProduct (x := softmaxVec x) (y := v))

/-- The softmax logarithmic monotonicity sum is exactly the Euclidean
pairing `⟪softmaxVec x - softmaxVec y, x - y⟫_ℝ`. -/
private theorem softmaxLogPairing_eq_realInner
    [NeZero n] (x y : EuclideanSpace ℝ (Fin n)) :
    ∑ i,
      (softmax_point x.ofLp i - softmax_point y.ofLp i) *
        (Real.log (softmax_point x.ofLp i) - Real.log (softmax_point y.ofLp i)) =
      inner ℝ (softmaxVec x - softmaxVec y) (x - y) := by
  let sx : ℝ := ∑ j : Fin n, Real.exp (x.ofLp j)
  let sy : ℝ := ∑ j : Fin n, Real.exp (y.ofLp j)
  have hsum_diff :
      ∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) = 0 := by
    rw [Finset.sum_sub_distrib, sum_softmax_point, sum_softmax_point, sub_self]
  have hsum_eq :
      ∑ i,
        (softmax_point x.ofLp i - softmax_point y.ofLp i) *
          (Real.log (softmax_point x.ofLp i) - Real.log (softmax_point y.ofLp i)) =
        ∑ i,
          (softmax_point x.ofLp i - softmax_point y.ofLp i) * (x.ofLp i - y.ofLp i) := by
    -- Expand the softmax logarithms and cancel the common normalization constants.
    calc
      ∑ i,
          (softmax_point x.ofLp i - softmax_point y.ofLp i) *
            (Real.log (softmax_point x.ofLp i) - Real.log (softmax_point y.ofLp i))
          =
          ∑ i,
            (softmax_point x.ofLp i - softmax_point y.ofLp i) *
              ((x.ofLp i - y.ofLp i) - (Real.log sx - Real.log sy)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            have harg :
                (x.ofLp i - Real.log (∑ j : Fin n, Real.exp (x.ofLp j))) -
                    (y.ofLp i - Real.log (∑ j : Fin n, Real.exp (y.ofLp j))) =
                  (x.ofLp i - y.ofLp i) -
                    (Real.log (∑ j : Fin n, Real.exp (x.ofLp j)) -
                      Real.log (∑ j : Fin n, Real.exp (y.ofLp j))) := by
              ring
            rw [softmax_point_log (y := x.ofLp) i, softmax_point_log (y := y.ofLp) i]
            simpa using
              congrArg
                (fun t ↦
                  (softmax_point x.ofLp i - softmax_point y.ofLp i) * t)
                harg
      _ =
          ∑ i,
            ((softmax_point x.ofLp i - softmax_point y.ofLp i) * (x.ofLp i - y.ofLp i) -
              (softmax_point x.ofLp i - softmax_point y.ofLp i) * (Real.log sx - Real.log sy)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
      _ =
          (∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) * (x.ofLp i - y.ofLp i)) -
            ∑ i,
              (softmax_point x.ofLp i - softmax_point y.ofLp i) * (Real.log sx - Real.log sy) := by
            rw [Finset.sum_sub_distrib]
      _ =
          (∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) * (x.ofLp i - y.ofLp i)) -
            (Real.log sx - Real.log sy) *
              ∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) := by
            congr 1
            calc
              ∑ i,
                  (softmax_point x.ofLp i - softmax_point y.ofLp i) *
                    (Real.log sx - Real.log sy)
                  =
                  (∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i)) *
                    (Real.log sx - Real.log sy) := by
                      rw [Finset.sum_mul]
              _ =
                  (Real.log sx - Real.log sy) *
                    ∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) := by
                      ring
      _ = ∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) * (x.ofLp i - y.ofLp i) := by
            rw [hsum_diff]
            ring
  calc
    ∑ i,
        (softmax_point x.ofLp i - softmax_point y.ofLp i) *
          (Real.log (softmax_point x.ofLp i) - Real.log (softmax_point y.ofLp i))
      =
        ∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) * (x.ofLp i - y.ofLp i) :=
      hsum_eq
    _ = inner ℝ (softmaxVec x - softmaxVec y) (x - y) := by
      simpa [softmaxVec, dotProduct, mul_comm] using
        (EuclideanSpace.inner_eq_star_dotProduct
          (x := softmaxVec x - softmaxVec y) (y := x - y)).symm

/-- In nonzero dimension, the real log-sum-exp function has gradient `softmaxVec x` at `x`. -/
theorem hasGradientAt_logSumExpToReal [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (log_sum_exp_function y.ofLp).toReal)
      (softmaxVec x) x := by
  let sumExp : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ i, Real.exp (y.ofLp i)
  have hsumExp_pos : 0 < sumExp x := by
    -- Use one coordinate of the finite exponential sum to witness positivity.
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    refine lt_of_lt_of_le (Real.exp_pos (x.ofLp i0)) ?_
    simpa [sumExp] using
      (Finset.single_le_sum
        (fun j _ ↦ le_of_lt (Real.exp_pos (x.ofLp j)))
        (by simp : i0 ∈ (Finset.univ : Finset (Fin n))))
  -- Normalize the Euclidean dual pairing before identifying the derivative.
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsumExp :
      HasFDerivAt sumExp
        (∑ i,
          Real.exp (x.ofLp i) •
            (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i :
              EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        x := by
    -- Differentiate the partition function coordinatewise.
    simpa [sumExp] using
      (HasFDerivAt.fun_sum
        (u := Finset.univ)
        (fun i _ ↦ (PiLp.hasFDerivAt_apply 2 x i).exp))
  have hlog :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (sumExp y))
        ((sumExp x)⁻¹ •
          ∑ i,
            Real.exp (x.ofLp i) •
              (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i :
                EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        x := by
    exact hsumExp.log hsumExp_pos.ne'
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (log_sum_exp_function y.ofLp).toReal) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (sumExp y) := by
    funext y
    simp [sumExp, log_sum_exp_function_apply]
  rw [hfun]
  have hderiv_eq :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (softmaxVec x) =
        ((sumExp x)⁻¹ •
          ∑ i,
            Real.exp (x.ofLp i) •
              (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i :
                EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
    -- Compare the two candidate derivatives by evaluating them on an arbitrary direction.
    ext v
    rw [softmaxVec_toDual_apply]
    simp [sumExp, softmax_point, Finset.mul_sum, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]
  simpa [hderiv_eq] using hlog

/-- In nonzero dimension, the Euclidean softmax map is cocoercive with constant `1`:
its squared displacement is bounded by its pairing with the input displacement. -/
theorem norm_sq_softmaxVec_sub_le_inner [NeZero n]
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖softmaxVec x - softmaxVec y‖ ^ 2 ≤
      inner ℝ (softmaxVec x - softmaxVec y) (x - y) := by
  let Δs : EuclideanSpace ℝ (Fin n) := softmaxVec x - softmaxVec y
  let Δx : EuclideanSpace ℝ (Fin n) := x - y
  have hsq_coord :
      ∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) ^ 2 ≤
        ∑ i,
          (softmax_point x.ofLp i - softmax_point y.ofLp i) *
            (Real.log (softmax_point x.ofLp i) - Real.log (softmax_point y.ofLp i)) := by
    -- Sum the one-dimensional logarithmic monotonicity inequality over coordinates.
    refine Finset.sum_le_sum ?_
    intro i _
    exact Real.sq_sub_le_sub_mul_log_sub
      (softmax_point_pos x.ofLp i)
      (softmax_point_pos y.ofLp i)
      (softmax_point_le_one x.ofLp i)
      (softmax_point_le_one y.ofLp i)
  -- Rewrite the summed coordinate inequality as a Euclidean norm-square estimate.
  calc
    ‖Δs‖ ^ 2 = inner ℝ Δs Δs := by
      simpa [Δs] using (real_inner_self_eq_norm_sq Δs).symm
    _ = ∑ i, (softmax_point x.ofLp i - softmax_point y.ofLp i) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Δs, softmaxVec, pow_two]
    _ ≤
        ∑ i,
          (softmax_point x.ofLp i - softmax_point y.ofLp i) *
            (Real.log (softmax_point x.ofLp i) - Real.log (softmax_point y.ofLp i)) :=
      hsq_coord
    _ = inner ℝ Δs Δx := by
      simpa [Δs, Δx] using softmaxLogPairing_eq_realInner x y

/-- In nonzero dimension, the softmax map is `1`-Lipschitz in the Euclidean norm. -/
theorem norm_softmax_point_sub_le
    [NeZero n] (x y : EuclideanSpace ℝ (Fin n)) :
    ‖softmaxVec x - softmaxVec y‖ ≤ ‖x - y‖ := by
  let Δs : EuclideanSpace ℝ (Fin n) := softmaxVec x - softmaxVec y
  let Δx : EuclideanSpace ℝ (Fin n) := x - y
  have hsq_inner : ‖Δs‖ ^ 2 ≤ inner ℝ Δs Δx :=
    norm_sq_softmaxVec_sub_le_inner x y
  have hmul :
      ‖Δs‖ ^ 2 ≤ ‖Δs‖ * ‖Δx‖ := by
    exact le_trans hsq_inner (real_inner_le_norm Δs Δx)
  by_cases hzero : ‖Δs‖ = 0
  · -- If the softmax gap vanishes, the desired Lipschitz bound is immediate.
    simp [Δs, hzero]
  · -- Otherwise divide the norm-square inequality by the positive factor `‖Δs‖`.
    have hzero' : 0 ≠ ‖Δs‖ := by
      simpa [eq_comm] using hzero
    have hpos : 0 < ‖Δs‖ := lt_of_le_of_ne (norm_nonneg Δs) hzero'
    have hnonneg : 0 ≤ ‖Δx‖ := norm_nonneg Δx
    nlinarith [hmul]

/-- The log-sum-exp function
`x ↦ log (e^{x_1} + e^{x_2} + ⋯ + e^{x_n})` on Euclidean `ℝ^n` is globally `1`-smooth with
respect to the `l_2` norm. -/
theorem log_sum_exp_l2_function_is_one_smooth (n : ℕ) :
    is_l_smooth_on
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (log_sum_exp_function x).toReal)
      Set.univ 1 := by
  -- Use differentiability and the gradient-difference characterization of smoothness.
  rw [is_l_smooth_on_iff_forall_norm_sub_le]
  cases n with
  | zero =>
    have hconst :
        (fun x : EuclideanSpace ℝ (Fin 0) ↦ (log_sum_exp_function x).toReal) =
          fun _ : EuclideanSpace ℝ (Fin 0) ↦ 0 := by
      funext x
      simp [log_sum_exp_function_apply]
    rw [hconst]
    constructor
    · intro x _
      simpa using
        (differentiableAt_const (c := (0 : ℝ)) :
          DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ 0) x)
    · intro x _ y _
      simp
  | succ n =>
    constructor
    · intro x _
      simpa using (hasGradientAt_logSumExpToReal x).differentiableAt
    · intro x _ y _
      have hx :
          ∇ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (log_sum_exp_function z).toReal) x =
            softmaxVec x := by
        simpa using (hasGradientAt_logSumExpToReal x).gradient
      have hy :
          ∇ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ (log_sum_exp_function z).toReal) y =
            softmaxVec y := by
        simpa using (hasGradientAt_logSumExpToReal y).gradient
      rw [hx, hy]
      simpa using norm_softmax_point_sub_le x y

section

variable {m : ℕ} [NeZero m]

/-- The finite log-sum-exp potential `η μ` is differentiable at
every point. -/
theorem differentiableAt_eta
    (μ : PosReal) (x : EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ (η μ) x := by
  have hsum_diff :
      DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, Real.exp (y j / (μ : ℝ))) x := by
    -- Each summand is an exponential of a linear coordinate functional.
    refine DifferentiableAt.fun_sum ?_
    intro j hj
    have hproj_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦ y j) x := by
      exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).differentiableAt
    have hscaled_diff :
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦ (μ : ℝ)⁻¹ * y j) x := by
      simpa using (hproj_diff.const_mul ((μ : ℝ)⁻¹))
    simpa only [div_eq_mul_inv, mul_comm] using hscaled_diff.exp
  have hlog_diff :
      DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin m) ↦ Real.log (∑ j : Fin m, Real.exp (y j / (μ : ℝ)))) x := by
    -- The positive exponential sum keeps `Real.log` on its differentiable branch.
    exact hsum_diff.log (eta_sum_exp_pos μ x).ne'
  -- Multiplying by the fixed positive parameter `μ` preserves differentiability.
  change DifferentiableAt ℝ
    (fun y ↦ (μ : ℝ) * Real.log (∑ j : Fin m, Real.exp (y j / (μ : ℝ)))) x
  exact hlog_diff.const_mul (μ : ℝ)

/-- Uniformly shifting every coordinate by `c` leaves the gradient of
`η μ` unchanged. -/
theorem gradient_eta_add_constant
    (μ : PosReal) (x : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    ∇ (η μ) (x + EuclideanSpace.const c) = ∇ (η μ) x := by
  have hgrad_shifted :
      HasGradientAt (η μ) (∇ (η μ) (x + EuclideanSpace.const c)) (x + EuclideanSpace.const c) :=
    (differentiableAt_eta μ (x + EuclideanSpace.const c)).hasGradientAt
  have hgrad_base :
      HasGradientAt (η μ) (∇ (η μ) x) x :=
    (differentiableAt_eta μ x).hasGradientAt
  have htranslated :
      HasGradientAt
        (fun y : EuclideanSpace ℝ (Fin m) ↦ η μ (y + EuclideanSpace.const c))
        (∇ (η μ) (x + EuclideanSpace.const c))
        x := by
    -- Translating the input by a fixed vector does not change the derivative map.
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hasFDerivAt_comp_add_right (f := η μ) (x := x) (EuclideanSpace.const c)).2
      hgrad_shifted.hasFDerivAt
  have htranslated_from_value :
      HasGradientAt
        (fun y : EuclideanSpace ℝ (Fin m) ↦ η μ (y + EuclideanSpace.const c))
        (∇ (η μ) x)
        x := by
    -- Replace the translated function by the equal function `y ↦ c + η μ y`.
    have hvalue :
        (fun y : EuclideanSpace ℝ (Fin m) ↦ η μ (y + EuclideanSpace.const c)) =
          fun y ↦ c + η μ y := by
      funext y
      exact eta_add_constant μ y c
    rw [hvalue, hasGradientAt_iff_hasFDerivAt]
    exact hgrad_base.hasFDerivAt.const_add c
  exact HasGradientAt.unique htranslated htranslated_from_value

/-- Subtracting the same maximal coordinate from every component leaves the
gradient of the log-sum-exp potential unchanged. -/
-- Proof sketch: differentiate the explicit softmax formula for `η`, or differentiate the identity
-- from `eta_eq_coordinateMaximum_add_eta_centered` on regions where the maximizing index is fixed
-- and then use the explicit coordinate formula to remove the local partition.
theorem gradient_eta_eq_gradient_eta_centered
    (μ : PosReal) (u : EuclideanSpace ℝ (Fin m)) :
    ∇ (η μ) u = ∇ (η μ) (centeredByCoordinateMaximum u) := by
  -- Rewrite `u` as the centered vector plus its maximal-coordinate shift.
  calc
    ∇ (η μ) u =
        ∇ (η μ) (centeredByCoordinateMaximum u + EuclideanSpace.const (coordinateMaximum u)) := by
      rw [centeredByCoordinateMaximum_add_coordinateMaximum u]
    _ = ∇ (η μ) (centeredByCoordinateMaximum u) := by
      simpa using
        gradient_eta_add_constant μ (centeredByCoordinateMaximum u) (coordinateMaximum u)

end
