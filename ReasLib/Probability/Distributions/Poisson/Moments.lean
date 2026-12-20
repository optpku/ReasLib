/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moments of the Poisson distribution

Viewed as a real-valued variable, a Poisson count of rate `r` has mean and variance
`r` and second raw moment `r² + r`. The same integrability and variance formulas
apply to random variables with this law. Its moment-generating function at
`u` is `exp (r * (exp u - 1))`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

noncomputable section

open scoped ProbabilityTheory NNReal

namespace ProbabilityTheory

/-- The square of the identity is integrable under `Po(ℝ, r)`. -/
lemma integrable_sq_id_map_cast_poissonMeasure (r : ℝ≥0) :
    MeasureTheory.Integrable (fun x : ℝ ↦ x ^ 2) Po(ℝ, r) := by
  let firstFactorial : ℕ → ℝ :=
    fun n ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (n : ℝ)
  let secondFactorial : ℕ → ℝ :=
    fun n ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) *
        ((n : ℝ) * ((n : ℝ) - 1))
  have hfirstShift :
      (fun n : ℕ ↦ firstFactorial (n + 1)) =
        fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
    funext n
    dsimp [firstFactorial]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    rw [Nat.cast_add, Nat.cast_one]
    have h0 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h0, h1]
  have hsecondShift :
      (fun n : ℕ ↦ secondFactorial (n + 2)) =
        fun n : ℕ ↦
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
    funext n
    dsimp [secondFactorial]
    rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    have h0 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h0, h1, h2]
    ring_nf
  have hs_first : Summable firstFactorial := by
    exact (summable_nat_add_iff 1 (f := firstFactorial)).1 <| by
      have hbase :
        Summable (fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ))) := by
        exact (Real.summable_pow_div_factorial (r : ℝ)).mul_left
          (Real.exp (-(r : ℝ)) * (r : ℝ))
      rwa [hfirstShift]
  have hs_second : Summable secondFactorial := by
    exact (summable_nat_add_iff 2 (f := secondFactorial)).1 <| by
      have hbase :
        Summable (fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 * ((r : ℝ) ^ n / (Nat.factorial n : ℝ))) := by
        exact (Real.summable_pow_div_factorial (r : ℝ)).mul_left
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2)
      rwa [hsecondShift]
  -- Rewrite the square moment as the sum of the first two factorial moments.
  have h_nat : MeasureTheory.Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) Po(r) := by
    rw [integrable_poissonMeasure_iff]
    convert hs_second.add hs_first using 1
    funext n
    change
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * ‖(n : ℝ) ^ 2‖ =
        secondFactorial n + firstFactorial n
    have hnorm : ‖((n : ℝ) ^ 2)‖ = (n : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      positivity
    rw [hnorm]
    dsimp [firstFactorial, secondFactorial]
    ring
  exact (MeasureTheory.integrable_map_measure (by fun_prop) (by fun_prop)).2 h_nat

/-- The identity function has expectation equal to the Poisson rate under `Po(ℝ, r)`. -/
theorem integral_id_map_cast_poissonMeasure (r : ℝ≥0) :
    ∫ x, x ∂Po(ℝ, r) = (r : ℝ) := by
  let firstFactorial : ℕ → ℝ :=
    fun n ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (n : ℝ)
  have hfirstShift :
      (fun n : ℕ ↦ firstFactorial (n + 1)) =
        fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
    funext n
    dsimp [firstFactorial]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    rw [Nat.cast_add, Nat.cast_one]
    have h0 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h0, h1]
  have hs_first : Summable firstFactorial := by
    exact (summable_nat_add_iff 1 (f := firstFactorial)).1 <| by
      have hbase :
        Summable (fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ))) := by
        exact (Real.summable_pow_div_factorial (r : ℝ)).mul_left
          (Real.exp (-(r : ℝ)) * (r : ℝ))
      rwa [hfirstShift]
  -- Shift the series once so that the factor `n` cancels against `(n + 1)!`.
  calc
    ∫ x, x ∂Po(ℝ, r) = ∫ n, (n : ℝ) ∂Po(r) := by
      simpa using
        (MeasureTheory.integral_map (μ := Po(r)) (φ := Nat.cast)
          (hφ := by fun_prop) (f := fun x : ℝ ↦ x) aestronglyMeasurable_id)
    _ = ∑' n, firstFactorial n := by
      rw [integral_poissonMeasure]
      simp [firstFactorial]
    _ = ∑ i ∈ Finset.range 1, firstFactorial i + ∑' i, firstFactorial (i + 1) := by
      symm
      exact Summable.sum_add_tsum_nat_add 1 hs_first
    _ = ∑' i, firstFactorial (i + 1) := by
      simp [firstFactorial]
    _ = ∑' n, Real.exp (-(r : ℝ)) * (r : ℝ) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
      rw [hfirstShift]
    _ = (Real.exp (-(r : ℝ)) * (r : ℝ)) * ∑' n, (r : ℝ) ^ n / (Nat.factorial n : ℝ) := by
      rw [tsum_mul_left]
    _ = (Real.exp (-(r : ℝ)) * (r : ℝ)) * NormedSpace.exp (r : ℝ) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).tsum_eq]
    _ = (Real.exp (-(r : ℝ)) * (r : ℝ)) * Real.exp (r : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
    _ = (r : ℝ) := by
      calc
        (Real.exp (-(r : ℝ)) * (r : ℝ)) * Real.exp (r : ℝ)
            = (r : ℝ) * (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) := by ring
        _ = (r : ℝ) * Real.exp (-(r : ℝ) + r) := by rw [← Real.exp_add]
        _ = (r : ℝ) := by simp

/-- The second moment of the identity under `Po(ℝ, r)` is `r^2 + r`. -/
lemma integral_sq_id_map_cast_poissonMeasure (r : ℝ≥0) :
    ∫ x, x ^ 2 ∂Po(ℝ, r) = (r : ℝ) ^ 2 + r := by
  let firstFactorial : ℕ → ℝ :=
    fun n ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) * (n : ℝ)
  let secondFactorial : ℕ → ℝ :=
    fun n ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ) *
        ((n : ℝ) * ((n : ℝ) - 1))
  have hsecondShift :
      (fun n : ℕ ↦ secondFactorial (n + 2)) =
        fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 * ((r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
    funext n
    dsimp [secondFactorial]
    rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    have h0 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h0, h1, h2]
    ring_nf
  have hs_first : Summable firstFactorial := by
    exact (summable_nat_add_iff 1 (f := firstFactorial)).1 <| by
      have hbase :
        Summable (fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ))) := by
        exact (Real.summable_pow_div_factorial (r : ℝ)).mul_left
          (Real.exp (-(r : ℝ)) * (r : ℝ))
      have hfirstShift :
        (fun n : ℕ ↦ firstFactorial (n + 1)) =
          fun n : ℕ ↦
            (Real.exp (-(r : ℝ)) * (r : ℝ)) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
        funext n
        dsimp [firstFactorial]
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
        rw [Nat.cast_add, Nat.cast_one]
        have h0 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
        have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h0, h1]
      rwa [hfirstShift]
  have hs_second : Summable secondFactorial := by
    exact (summable_nat_add_iff 2 (f := secondFactorial)).1 <| by
      have hbase :
        Summable (fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 * ((r : ℝ) ^ n / (Nat.factorial n : ℝ))) := by
        exact (Real.summable_pow_div_factorial (r : ℝ)).mul_left
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2)
      rwa [hsecondShift]
  have hsecond :
      ∑' n, secondFactorial n = (r : ℝ) ^ 2 := by
    calc
      ∑' n, secondFactorial n
          = ∑ i ∈ Finset.range 2, secondFactorial i + ∑' i, secondFactorial (i + 2) := by
              symm
              exact Summable.sum_add_tsum_nat_add 2 hs_second
      _ = ∑' i, secondFactorial (i + 2) := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
            simp [secondFactorial]
      _ = ∑' n, Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 * ((r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
            rw [hsecondShift]
      _ = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2) * ∑' n, (r : ℝ) ^ n / (Nat.factorial n : ℝ) := by
            rw [tsum_mul_left]
      _ = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2) * NormedSpace.exp (r : ℝ) := by
            rw [(NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).tsum_eq]
      _ = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2) * Real.exp (r : ℝ) := by
            rw [Real.exp_eq_exp_ℝ]
      _ = (r : ℝ) ^ 2 := by
            calc
              (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2) * Real.exp (r : ℝ)
                  = (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) := by ring
              _ = (r : ℝ) ^ 2 * Real.exp (-(r : ℝ) + r) := by rw [← Real.exp_add]
              _ = (r : ℝ) ^ 2 := by simp
  have hfirst :
      ∑' n, firstFactorial n = (r : ℝ) := by
    calc
      ∑' n, firstFactorial n = ∫ n, (n : ℝ) ∂Po(r) := by
        rw [integral_poissonMeasure]
        simp [firstFactorial]
      _ = ∫ x, x ∂Po(ℝ, r) := by
        symm
        simpa using
          (MeasureTheory.integral_map (μ := Po(r)) (φ := Nat.cast)
            (hφ := by fun_prop) (f := fun x : ℝ ↦ x) aestronglyMeasurable_id)
      _ = (r : ℝ) := integral_id_map_cast_poissonMeasure r
  -- Express `x^2` as `x (x - 1) + x` and evaluate the two factorial moments.
  calc
    ∫ x, x ^ 2 ∂Po(ℝ, r) = ∫ n, (n : ℝ) ^ 2 ∂Po(r) := by
      simpa using
        (MeasureTheory.integral_map (μ := Po(r)) (φ := Nat.cast)
          (hφ := by fun_prop) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop))
    _ = ∑' n, (secondFactorial n + firstFactorial n) := by
      rw [integral_poissonMeasure]
      congr with n
      dsimp [firstFactorial, secondFactorial]
      ring
    _ = ∑' n, secondFactorial n + ∑' n, firstFactorial n := by
      exact (hs_second.hasSum.add hs_first.hasSum).tsum_eq
    _ = (r : ℝ) ^ 2 + r := by rw [hsecond, hfirst]

/-- The identity function has variance equal to the Poisson rate under `Po(ℝ, r)`. -/
theorem variance_id_map_cast_poissonMeasure (r : ℝ≥0) :
    Var[id; Po(ℝ, r)] = (r : ℝ) := by
  have hmem : MeasureTheory.MemLp (fun x : ℝ ↦ x) 2 Po(ℝ, r) :=
    (MeasureTheory.memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_sq_id_map_cast_poissonMeasure r)
  have hsq : ∫ x : ℝ, ((fun y : ℝ ↦ y) ^ 2) x ∂Po(ℝ, r) = (r : ℝ) ^ 2 + r := by
    simpa using integral_sq_id_map_cast_poissonMeasure r
  rw [show Var[id; Po(ℝ, r)] = Var[fun x : ℝ ↦ x; Po(ℝ, r)] by rfl]
  rw [variance_eq_sub hmem, hsq, integral_id_map_cast_poissonMeasure]
  ring

/-- The identity function is integrable under the real Poisson law `Po(ℝ, r)`. -/
lemma integrable_id_map_cast_poissonMeasure (r : ℝ≥0) :
    MeasureTheory.Integrable (fun x : ℝ ↦ x) Po(ℝ, r) := by
  have hmem : MeasureTheory.MemLp (fun x : ℝ ↦ x) 2 Po(ℝ, r) :=
    (MeasureTheory.memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_sq_id_map_cast_poissonMeasure r)
  exact hmem.integrable (by norm_num)

/-- The centered identity function has mean zero under the real Poisson law `Po(ℝ, r)`. -/
lemma integral_centered_id_map_cast_poissonMeasure_eq_zero (r : ℝ≥0) :
    ∫ x, (x - (r : ℝ)) ∂Po(ℝ, r) = 0 := by
  rw [MeasureTheory.integral_sub (integrable_id_map_cast_poissonMeasure r)
    (MeasureTheory.integrable_const _), integral_id_map_cast_poissonMeasure]
  simp

/-- A real random variable with Poisson law `Po(ℝ, r)` belongs to `L²` under its sampling
measure. -/
lemma HasLaw.memLp_two_of_poisson {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {Y : Ω → ℝ} {r : ℝ≥0} (hY : HasLaw Y Po(ℝ, r) μ) :
    MeasureTheory.MemLp Y 2 μ := by
  have hmem : MeasureTheory.MemLp (fun x : ℝ ↦ x) 2 Po(ℝ, r) :=
    (MeasureTheory.memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_sq_id_map_cast_poissonMeasure r)
  rw [← hY.map_eq] at hmem
  exact hmem.comp_of_map hY.aemeasurable

/-- Under a probability measure, the self-covariance of a real random variable with Poisson
law `Po(ℝ, r)` is the rate `r`. -/
lemma HasLaw.covariance_self_eq_poisson_rate {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {r : ℝ≥0} (hY : HasLaw Y Po(ℝ, r) μ) :
    cov[Y, Y; μ] = (r : ℝ) := by
  rw [covariance_self hY.aemeasurable, hY.variance_eq, variance_id_map_cast_poissonMeasure]

section

open MeasureTheory

/-- A real function on the naturals is integrable under a finite measure when the series
of its norms weighted by singleton masses is summable. -/
private theorem integrable_natMeasure_of_summableNorm (μ : Measure ℕ) [IsFiniteMeasure μ]
    (f : ℕ → ℝ) (hf : Summable (fun n : ℕ ↦ (μ {n}).toReal * ‖f n‖)) :
    Integrable f μ := by
  -- Expand the finite measure into singleton atoms.
  rw [← Measure.sum_smul_dirac μ]
  exact (integrable_sum_dirac_iff (fun n : ℕ ↦ measure_ne_top μ {n})).2 hf

/-- At every real argument `u`, the moment-generating function of a Poisson count of rate
`lam` cast to the reals is `exp (lam * (exp u - 1))`. -/
theorem mgf_cast_poissonMeasure (lam : ℝ≥0) (u : ℝ) :
    mgf (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure lam) u =
      Real.exp ((lam : ℝ) * (Real.exp u - 1)) := by
  have hseries :
      HasSum
        (fun n : ℕ ↦
          Real.exp (-(lam : ℝ)) * (((lam : ℝ) * Real.exp u) ^ n / ↑n.factorial))
        (Real.exp (-(lam : ℝ)) * Real.exp ((lam : ℝ) * Real.exp u)) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ) * Real.exp u)).mul_left
        (Real.exp (-(lam : ℝ)))
  have hterm (n : ℕ) :
      (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / ↑n.factorial) * Real.exp (u * (n : ℝ)) =
        Real.exp (-(lam : ℝ)) * (((lam : ℝ) * Real.exp u) ^ n / ↑n.factorial) := by
    rw [mul_comm u (n : ℝ), Real.exp_nat_mul, mul_pow]
    have hfac : (↑n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  have hsummable :
      Summable (fun n : ℕ ↦ (poissonMeasure lam {n}).toReal * ‖Real.exp (u * (n : ℝ))‖) := by
    refine hseries.summable.congr ?_
    intro n
    change _ = (poissonMeasure lam).real {n} * ‖Real.exp (u * (n : ℝ))‖
    rw [poissonMeasure_real_singleton, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (hterm n).symm
  have hint := integrable_natMeasure_of_summableNorm (poissonMeasure lam) _ hsummable
  -- Expand the expectation as a singleton series and apply the exponential power series.
  calc
    mgf (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure lam) u
      = ∫ n, Real.exp (u * (n : ℝ)) ∂poissonMeasure lam := rfl
    _ = ∑' n : ℕ, Real.exp (-(lam : ℝ)) * (((lam : ℝ) * Real.exp u) ^ n / ↑n.factorial) := by
      rw [integral_poissonMeasure' hint]
      exact tsum_congr fun n ↦ by simpa only [smul_eq_mul] using hterm n
    _ = Real.exp (-(lam : ℝ)) * Real.exp ((lam : ℝ) * Real.exp u) := hseries.tsum_eq
    _ = Real.exp ((lam : ℝ) * (Real.exp u - 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring

end

end ProbabilityTheory
