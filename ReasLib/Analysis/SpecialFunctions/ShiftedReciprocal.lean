/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Monotonicity of a quotient of shifted reciprocal sums

For finitely many nonnegative spectral values, let `Sₖ(μ)` be the sum of
the reciprocals of their shifts by `μ` to power `k`, weighted by squared
coordinates. If the coordinate array is nonzero, `S₁(μ) / √S₂(μ)` is
nondecreasing for positive `μ`. Its derivative has a positive denominator
and numerator `S₁(μ) * S₃(μ) - S₂(μ)^2`, which is nonnegative by
Cauchy–Schwarz. This quotient occurs in the Levenberg–Marquardt analysis.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 7.
-/

public section

namespace ShiftedReciprocal

/-- Positive damping shifts every nonnegative spectral value
into the open positive ray. -/
private lemma spectral_shifted_pos {ι : Type*}
    {eigs : ι → ℝ} (heigs : ∀ i, 0 ≤ eigs i) {μ : ℝ} (hμ : 0 < μ) (i : ι) :
    0 < eigs i + μ := by
  linarith [heigs i, hμ]

/-- The sum of squared shifted reciprocals weighted by squared coordinates is positive
when the coordinate array is nonzero. -/
private lemma spectral_shifted_sq_sum_pos_of_nonzero {ι : Type*} [Fintype ι]
    {eigs : ι → ℝ} (heigs : ∀ i, 0 ≤ eigs i) {v : ι → ℝ} (hv : v ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) :
    0 < ∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    ext j
    by_contra hj
    exact h ⟨j, hj⟩
  have hshift : 0 < eigs i + μ := spectral_shifted_pos heigs hμ i
  have hterm_pos : 0 < (v i) ^ 2 / (eigs i + μ) ^ 2 := by
    have hnum : 0 < (v i) ^ 2 := by
      nlinarith [sq_pos_of_ne_zero hi]
    exact div_pos hnum (pow_pos hshift 2)
  have hle :
      (v i) ^ 2 / (eigs i + μ) ^ 2 ≤ ∑ j, (v j) ^ 2 / (eigs j + μ) ^ 2 := by
    simpa using
      (Finset.single_le_sum (f := fun j : ι ↦ (v j) ^ 2 / (eigs j + μ) ^ 2)
        (fun j _ ↦ by
          exact div_nonneg (sq_nonneg _) (pow_two_nonneg _))
        (by simp : i ∈ (Finset.univ : Finset (ι))))
  -- A single strictly positive summand already forces the full finite sum to be positive.
  exact lt_of_lt_of_le hterm_pos hle

/-- One shifted reciprocal spectral term has derivative
`-c / (λ + μ)^2` on the positive damping ray. -/
private lemma shiftedInverseTerm_hasDerivWithinAt
    (coeff eig : ℝ) {μ : ℝ} (hshift : 0 < eig + μ) :
    HasDerivWithinAt
      (fun t : ℝ ↦ coeff / (eig + t))
      (-(coeff / (eig + μ) ^ 2))
      (Set.Ioi 0) μ := by
  have hden : HasDerivWithinAt (fun t : ℝ ↦ eig + t) 1 (Set.Ioi 0) μ := by
    -- The denominator is affine in `t`, so its derivative is the constant `1`.
    simpa using (hasDerivWithinAt_id μ (Set.Ioi 0)).const_add eig
  have hinv := hden.inv hshift.ne'
  have hderiv_eq : coeff * (-1 / (eig + μ) ^ 2) = -(coeff / (eig + μ) ^ 2) := by
    ring
  -- Rescale the reciprocal derivative by the constant numerator `coeff`.
  simpa [Pi.inv_apply, Pi.mul_apply, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    hderiv_eq ▸ hinv.const_mul coeff

/-- One shifted squared reciprocal spectral term has
derivative `-2c / (λ + μ)^3` on the positive damping ray. -/
private lemma shiftedInverseSqTerm_hasDerivWithinAt
    (coeff eig : ℝ) {μ : ℝ} (hshift : 0 < eig + μ) :
    HasDerivWithinAt
      (fun t : ℝ ↦ coeff / (eig + t) ^ 2)
      (-(2 * coeff / (eig + μ) ^ 3))
      (Set.Ioi 0) μ := by
  have hden : HasDerivWithinAt (fun t : ℝ ↦ eig + t) 1 (Set.Ioi 0) μ := by
    -- As above, the shifted denominator is affine in the damping parameter.
    simpa using (hasDerivWithinAt_id μ (Set.Ioi 0)).const_add eig
  have hinv := hden.inv hshift.ne'
  have hinvSq := hinv.mul hinv
  have hmul := hinvSq.const_mul coeff
  have hmul' :
      HasDerivWithinAt
        (fun t : ℝ ↦ coeff * ((fun t : ℝ ↦ eig + t)⁻¹ t * (fun t : ℝ ↦ eig + t)⁻¹ t))
        (-(2 * coeff / (eig + μ) ^ 3))
        (Set.Ioi 0) μ := by
    -- Normalize the derivative value of the inverse-square product.
    refine hmul.congr_deriv ?_
    simp [Pi.inv_apply, div_eq_mul_inv, pow_two, pow_three, mul_assoc, mul_left_comm, mul_comm]
    field_simp [hshift.ne']
    ring
  -- Replace the inverse-square product with the equivalent reciprocal-square quotient.
  refine hmul'.congr ?_ ?_
  · intro t ht
    simp [Pi.inv_apply, div_eq_mul_inv, pow_two]
  · simp [Pi.inv_apply, div_eq_mul_inv, pow_two]

/-- The Cauchy–Schwarz defect of the first three shifted reciprocal sums is nonnegative. -/
private lemma spectral_cauchy_schwarz_defect_nonneg {ι : Type*} [Fintype ι]
    {eigs : ι → ℝ} (heigs : ∀ i, 0 ≤ eigs i) (v : ι → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 ≤
      (∑ i, (v i) ^ 2 / (eigs i + μ)) * (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 3) -
        (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) ^ 2 := by
  have hcs :
      (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) ^ 2 ≤
        (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 3) * (∑ i, (v i) ^ 2 / (eigs i + μ)) := by
    -- Apply the finitary squared Cauchy-Schwarz inequality directly to the three spectral sums.
    exact
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := (Finset.univ : Finset (ι)))
        (r := fun i ↦ (v i) ^ 2 / (eigs i + μ) ^ 2)
        (f := fun i ↦ (v i) ^ 2 / (eigs i + μ) ^ 3)
        (g := fun i ↦ (v i) ^ 2 / (eigs i + μ))
        (fun i _ ↦ by
          exact div_nonneg (sq_nonneg _) (pow_nonneg (spectral_shifted_pos heigs hμ i).le 3))
        (fun i _ ↦ by
          exact div_nonneg (sq_nonneg _) (spectral_shifted_pos heigs hμ i).le)
        (fun i _ ↦ by
          have hshift : 0 < eigs i + μ := spectral_shifted_pos heigs hμ i
          field_simp [hshift.ne']
          nlinarith)
  -- Rewriting the inequality into the target defect form finishes the sign computation.
  nlinarith [hcs]

/-- The first shifted spectral sum differentiates to the
negative second shifted sum. -/
private lemma spectral_inverse_sum_hasDerivWithinAt {ι : Type*} [Fintype ι]
    {eigs : ι → ℝ} (heigs : ∀ i, 0 ≤ eigs i) (v : ι → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivWithinAt
      (fun t : ℝ ↦ ∑ i, (v i) ^ 2 / (eigs i + t))
      (-(∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2))
      (Set.Ioi 0) μ := by
  -- Sum the one-dimensional reciprocal derivative over the finite spectral index set.
  simpa using
    (HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (ι))) fun i _ ↦
      shiftedInverseTerm_hasDerivWithinAt ((v i) ^ 2) (eigs i) (spectral_shifted_pos heigs hμ i))

/-- The second shifted spectral sum differentiates to the
negative doubled third shifted sum. -/
private lemma spectral_inverse_sq_sum_hasDerivWithinAt {ι : Type*} [Fintype ι]
    {eigs : ι → ℝ} (heigs : ∀ i, 0 ≤ eigs i) (v : ι → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivWithinAt
      (fun t : ℝ ↦ ∑ i, (v i) ^ 2 / (eigs i + t) ^ 2)
      (-(2 * ∑ i, (v i) ^ 2 / (eigs i + μ) ^ 3))
      (Set.Ioi 0) μ := by
  -- Sum the coordinatewise cubic-reciprocal derivative formulas over the spectral index set.
  have hsum :
      HasDerivWithinAt
        (fun t : ℝ ↦ ∑ i, (v i) ^ 2 / (eigs i + t) ^ 2)
        (∑ i, -(2 * (v i) ^ 2 / (eigs i + μ) ^ 3))
        (Set.Ioi 0) μ := by
    exact
      HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (ι))) fun i _ ↦
        shiftedInverseSqTerm_hasDerivWithinAt ((v i) ^ 2) (eigs i)
          (spectral_shifted_pos heigs hμ i)
  -- Reassociate the constant factor `2` outside the finite sum.
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- The derivative of the shifted reciprocal quotient is its Cauchy–Schwarz defect
divided by the three-halves power of the squared-reciprocal sum. -/
private lemma lm_scalar_quotient_hasDerivWithinAt {ι : Type*} [Fintype ι]
    {eigs : ι → ℝ} (heigs : ∀ i, 0 ≤ eigs i) (v : ι → ℝ) (hv : v ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) :
    HasDerivWithinAt
      (fun t : ℝ ↦
        (∑ i, (v i) ^ 2 / (eigs i + t)) /
          Real.sqrt (∑ i, (v i) ^ 2 / (eigs i + t) ^ 2))
      (((∑ i, (v i) ^ 2 / (eigs i + μ)) * (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 3) -
            (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) ^ 2) /
          ((∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) *
            Real.sqrt (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2)))
      (Set.Ioi 0) μ := by
  let s1 : ℝ → ℝ := fun t ↦ ∑ i, (v i) ^ 2 / (eigs i + t)
  let s2 : ℝ → ℝ := fun t ↦ ∑ i, (v i) ^ 2 / (eigs i + t) ^ 2
  let s3 : ℝ := ∑ i, (v i) ^ 2 / (eigs i + μ) ^ 3
  have hs2_pos : 0 < s2 μ := by
    -- The square-sum denominator is strictly positive for nonzero coefficients.
    simpa [s2] using spectral_shifted_sq_sum_pos_of_nonzero heigs hv hμ
  have hs2_ne : s2 μ ≠ 0 := ne_of_gt hs2_pos
  have hsqrt_ne : Real.sqrt (s2 μ) ≠ 0 := (Real.sqrt_pos.2 hs2_pos).ne'
  have hs1_deriv : HasDerivWithinAt s1 (-(s2 μ)) (Set.Ioi 0) μ := by
    -- The numerator derivative is the first reciprocal-sum identity.
    simpa [s1, s2] using spectral_inverse_sum_hasDerivWithinAt heigs v hμ
  have hs2_deriv : HasDerivWithinAt s2 (-(2 * s3)) (Set.Ioi 0) μ := by
    -- The denominator-square derivative is the second reciprocal-sum identity.
    simpa [s2, s3] using spectral_inverse_sq_sum_hasDerivWithinAt heigs v hμ
  have hsqrt_deriv :
      HasDerivWithinAt (fun t : ℝ ↦ Real.sqrt (s2 t))
        (-(2 * s3) / (2 * Real.sqrt (s2 μ)))
        (Set.Ioi 0) μ := by
    -- Differentiate the square root of the positive denominator sum.
    simpa using hs2_deriv.sqrt hs2_ne
  have hquot :
      HasDerivWithinAt
        (fun t : ℝ ↦ s1 t / Real.sqrt (s2 t))
        (((-(s2 μ)) * Real.sqrt (s2 μ) -
              s1 μ * (-(2 * s3) / (2 * Real.sqrt (s2 μ)))) /
            (Real.sqrt (s2 μ)) ^ 2)
        (Set.Ioi 0) μ := by
    -- The quotient rule assembles the quotient derivative before algebraic normalization.
    exact hs1_deriv.div hsqrt_deriv hsqrt_ne
  have hsqrt_sq : (Real.sqrt (s2 μ)) ^ 2 = s2 μ := by
    rw [Real.sq_sqrt hs2_pos.le]
  have hsimp :
      (((-(s2 μ)) * Real.sqrt (s2 μ) -
            s1 μ * (-(2 * s3) / (2 * Real.sqrt (s2 μ)))) /
          (Real.sqrt (s2 μ)) ^ 2) =
        ((s1 μ * s3 - (s2 μ) ^ 2) / (s2 μ * Real.sqrt (s2 μ))) := by
    -- Clearing the positive square-root denominator recovers the Cauchy–Schwarz defect formula.
    rw [hsqrt_sq]
    field_simp [hs2_ne, hsqrt_ne]
    nlinarith [hsqrt_sq]
  simpa [s1, s2, s3] using hsimp ▸ hquot

/-- For nonnegative shifts and a nonzero finite array of coefficients, the sum of
squared coefficients over the shifted denominators, divided by the square root of the
corresponding squared-denominator sum, is monotone in the positive shift parameter. -/
theorem monotoneOn_sum_div_sqrt_sum_sq {ι : Type*} [Fintype ι]
    {eigs : ι → ℝ} (heigs : ∀ i, 0 ≤ eigs i) (v : ι → ℝ) (hv : v ≠ 0) :
    MonotoneOn
      (fun μ : ℝ ↦
        (∑ i, (v i) ^ 2 / (eigs i + μ)) /
          Real.sqrt (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2))
      (Set.Ioi 0) := by
  let f' : ℝ → ℝ := fun μ ↦
    (((∑ i, (v i) ^ 2 / (eigs i + μ)) * (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 3) -
          (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) ^ 2) /
        ((∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) *
          Real.sqrt (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2)))
  refine monotoneOn_of_hasDerivWithinAt_nonneg
      (D := Set.Ioi 0)
      (f := fun μ : ℝ ↦
        (∑ i, (v i) ^ 2 / (eigs i + μ)) /
          Real.sqrt (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2))
      (f' := f')
      (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
  · intro μ hμ
    -- The derivative formula immediately provides continuity on the positive damping ray.
    exact (lm_scalar_quotient_hasDerivWithinAt heigs v hv hμ).continuousWithinAt
  · intro μ hμ
    have hμ' : 0 < μ := by
      simpa using hμ
    -- On the interior of `Set.Ioi 0`, the derivative is exactly the scalar quotient derivative.
    simpa [f'] using lm_scalar_quotient_hasDerivWithinAt heigs v hv hμ'
  · intro μ hμ
    have hμ' : 0 < μ := by
      simpa using hμ
    have hnum :
        0 ≤
          (∑ i, (v i) ^ 2 / (eigs i + μ)) * (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 3) -
            (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) ^ 2 := by
      exact spectral_cauchy_schwarz_defect_nonneg heigs v hμ'
    have hsq_pos :
        0 < ∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2 := by
      exact spectral_shifted_sq_sum_pos_of_nonzero heigs hv hμ'
    have hdenom_pos :
        0 <
          (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) *
            Real.sqrt (∑ i, (v i) ^ 2 / (eigs i + μ) ^ 2) := by
      -- Both factors in the derivative denominator are strictly positive on `μ > 0`.
      exact mul_pos hsq_pos (Real.sqrt_pos.2 hsq_pos)
    simpa [f'] using div_nonneg hnum hdenom_pos.le

end ShiftedReciprocal
