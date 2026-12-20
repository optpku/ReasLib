/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# First-order Euler–Maclaurin summation

The remainder can use any translate of the fractional part.
The centered choice gives the first Bernoulli function, while the
uncentered choice matches the Abel continuation kernel of zeta.
-/

public section

open MeasureTheory Finset

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

theorem Finset.sum_Ioc_eq_integral_add_fract (c : 𝕜)
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hd : IntervalIntegrable (deriv f) volume a b) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      (Int.fract a - c) * f a - (Int.fract b - c) * f b +
      (∫ t in a..b, f t) + ∫ t in a..b, (Int.fract t - c) * deriv f t := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hd
  have hsum := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ (1 : 𝕜)) ha hab hf hi
  have hu := integrableOn_mul_sum_Icc (m := 0) (fun _ ↦ (1 : 𝕜)) ha hi
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum hu
  have hlin (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (x : 𝕜) + (1 - c)) 1 t := by
    rw [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  have hfrac (t : ℝ) (ht : 0 ≤ t) : ((Int.fract t : ℝ) : 𝕜) = t - (⌊t⌋₊ : 𝕜) := by
    rw [show Int.fract t = t - ⌊t⌋₊ by rw [natCast_floor_eq_intCast_floor ht, Int.fract]]
    push_cast
    rfl
  have hrem : (∫ t in a..b, (Int.fract t - c) * deriv f t) =
      (∫ t in a..b, (t + (1 - c)) * deriv f t) -
        ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) := by
    rw [← intervalIntegral.integral_sub (hd.continuousOn_mul (by fun_prop))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hu)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [hfrac t (ha.trans ht.1)]
    ring
  rw [← Set.uIcc_of_le hab] at hf
  rw [hsum, ← intervalIntegral.integral_of_le hab, hrem,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ ↦ hlin t)
      (fun t ht ↦ (hf t ht).hasDerivAt) (by simp) hd, hfrac a ha, hfrac b (ha.trans hab)]
  simp only [one_mul]
  ring

/-- Finite logarithm sum with exact centered remainder. -/
theorem Real.sum_log_eq_integral_fract {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n =
      x * Real.log x - (Int.fract x - 1/2) * Real.log x - x + 1 +
        ∫ t in 1..x, (Int.fract t - 1/2) / t := by
  have hd : IntervalIntegrable (deriv Real.log) volume 1 x := by
    rw [Real.deriv_log']
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact continuousOn_inv₀.mono (by grind)
  have h := Finset.sum_Ioc_eq_integral_add_fract (1/2) zero_le_one hx
    (fun t ht ↦ (Real.hasDerivAt_log (zero_lt_one.trans_le ht.1).ne').differentiableAt) hd
  have hz : ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n = ∑ n ∈ Ioc 1 ⌊x⌋₊, Real.log n := by
    change ∑ n ∈ Icc 1 ⌊x⌋₊, Real.log n = _
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.le_floor (by simpa using hx))]
    simp
  simp only [Nat.floor_one, RCLike.ofReal_real_eq_id, id_eq, Real.log_one, mul_zero,
    integral_log, Real.deriv_log'] at h
  rw [hz, h]
  simp only [div_eq_mul_inv]
  ring
