/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Normed.Module.Connected
import ReasLib.Analysis.Analytic.Parity
import ReasLib.Topology.Algebra.InfiniteSum.Multiplicity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import ReasLib.Analysis.Complex.CauchySeries

/-!
# Cotangent partial fractions away from the integers

Local normal convergence and the identity principle extend the derivative
formula from the upper half-plane to the entire complement of the lattice.
-/

public section

open Real Set Filter
open scoped Topology

namespace Complex

theorem summable_one_div_add_int_pow (z : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℤ ↦ 1 / (z + n) ^ k) := by
  simpa only [Int.cast_one, one_mul, zpow_natCast, one_div] using
    EisensteinSeries.linear_right_summable z 1 (k := k) (by exact_mod_cast hk)

/-- Integer translates of inverse powers are normally summable away from the integers. -/
theorem analyticOnNhd_tsum_one_div_add_int_pow {k : ℕ} (hk : 2 ≤ k) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℤ, 1 / (z + n) ^ k) integerComplement := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_compl_range_intCast z hz
  have hs : Summable (fun n : ℤ ↦ 1 / (z - -(n : ℂ)) ^ k) := by
    simpa only [sub_neg_eq_add] using summable_one_div_add_int_pow z hk
  have hp (n : ℤ) (_ : (1 : ℂ) ≠ 0) : r ≤ ‖z - -(n : ℂ)‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact le_of_not_gt fun h ↦ hsub (Metric.mem_ball.mpr h) ⟨-n, Int.cast_neg n⟩
  simpa only [sub_neg_eq_add] using
    analyticAt_tsum_div_sub_pow (c := fun _ ↦ 1) (p := fun n : ℤ ↦ -(n : ℂ)) hs hr hp

/-- The derivative formula also holds on the real axis between consecutive poles. -/
theorem iteratedDeriv_pi_mul_cot_pi_mul {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ integerComplement) :
    iteratedDeriv k (fun x : ℂ ↦ π * cot (π * x)) z =
      (-1) ^ k * k.factorial * ∑' n : ℤ, 1 / (z + n) ^ (k + 1) := by
  have hc : IsPreconnected integerComplement :=
    ((Set.countable_range ((↑) : ℤ → ℂ)).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hf : AnalyticOnNhd ℂ (iteratedDeriv k (fun x : ℂ ↦ π * cot (π * x)))
      integerComplement := by
    intro w hw
    rw [iteratedDeriv_eq_iterate]
    apply AnalyticAt.iterated_deriv
    exact analyticAt_const.mul ((Complex.analyticAt_cos.comp (by fun_prop)).div
      (Complex.analyticAt_sin.comp (by fun_prop)) (sin_pi_mul_ne_zero hw))
  have hg : AnalyticOnNhd ℂ (fun w : ℂ ↦ (-1 : ℂ) ^ k * k.factorial *
      ∑' n : ℤ, 1 / (w + n) ^ (k + 1)) integerComplement := fun w hw ↦
    analyticAt_const.mul (analyticOnNhd_tsum_one_div_add_int_pow (by omega) w hw)
  have hI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by show 0 < I.im; simp
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hc
    (UpperHalfPlane.coe_mem_integerComplement ⟨I, hI⟩) ?_ hz
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hI] with w hw
  rw [← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hw]
  exact iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hk hw

/-- The cotangent derivative at every nonsingular argument. -/
theorem hasDerivAt_cot {z : ℂ} (hz : sin z ≠ 0) :
    HasDerivAt cot (-(1 / sin z ^ 2)) z := by
  unfold cot
  convert! (hasDerivAt_cos z).div (hasDerivAt_sin z) hz using 1
  field_simp
  linear_combination Complex.sin_sq_add_cos_sq z

/-- Euler's partial fractions for the squared cosecant, including summability. -/
theorem hasSum_pi_sq_div_sin_sq {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n : ℤ ↦ 1 / (z + n) ^ 2) ((π : ℂ) ^ 2 / sin (π * z) ^ 2) := by
  have hd := ((hasDerivAt_cot (sin_pi_mul_ne_zero hz)).comp z
    ((hasDerivAt_id' z).const_mul (π : ℂ))).const_mul (π : ℂ)
  have h := iteratedDeriv_pi_mul_cot_pi_mul (k := 1) le_rfl hz
  simp only [Function.comp_def] at hd
  rw [iteratedDeriv_one, hd.deriv] at h
  apply (summable_one_div_add_int_pow z (k := 2) le_rfl).hasSum_iff.mpr
  norm_num at h
  simp only [one_div]
  rw [← h]
  ring

/-- Removing the pole at zero and grouping the others by distance. -/
theorem hasSum_pi_sq_div_sin_sq_sub_inv_sq {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 - z) ^ 2 + 1 / (n + 1 + z) ^ 2)
      ((π : ℂ) ^ 2 / sin (π * z) ^ 2 - 1 / z ^ 2) := by
  have h := (hasSum_pi_sq_div_sin_sq hz).pair_int
  simp only [Int.cast_zero, add_zero, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show z + -((n : ℂ) + 1) = -(n + 1 - z) by ring,
    neg_sq, add_comm z]

private theorem hasSum_cotTerm {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (cotTerm z) (π * cot (π * z) - 1 / z) :=
  (summable_cotTerm hz).hasSum_iff.mpr (cot_series_rep' hz).symm

/-- The even poles are precisely those of the cotangent at the half argument. -/
private theorem hasSum_cotTerm_even {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ cotTerm z (2 * n + 1)) ((π * cot (π * (z / 2)) - 1 / (z / 2)) / 2) := by
  have hz' : z / 2 ∈ integerComplement := by
    rintro ⟨k, hk⟩
    exact hz ⟨2 * k, by push_cast; rw [hk]; ring⟩
  refine ((hasSum_cotTerm hz').div_const 2).congr_fun fun n ↦ ?_
  unfold cotTerm
  push_cast
  rw [show z / 2 - (n + 1) = (z - (2 * n + 1 + 1)) / 2 by ring,
    show z / 2 + (n + 1) = (z + (2 * n + 1 + 1)) / 2 by ring,
    div_div_eq_mul_div, div_div_eq_mul_div]
  ring

/-- The alternating partial fractions yield the cosecant with its central
pole removed. The formula at zero holds by the conventions for inversion. -/
theorem hasSum_cosecant_sub_inv {z : ℂ} (hz : z = 0 ∨ z ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 2) * 2 * z / ((n + 1) ^ 2 - z ^ 2))
      (π / sin (π * z) - 1 / z) := by
  rcases hz with rfl | hz
  · simp
  have ho := hasSum_cotTerm_even hz
  have he : Summable fun n : ℕ ↦ cotTerm z (2 * n) :=
    (summable_cotTerm hz).comp_injective (i := fun n : ℕ ↦ 2 * n) (mul_right_injective₀ (two_ne_zero' ℕ))
  have ht := ((HasSum.even_add_odd (f := cotTerm z) he.hasSum ho).unique (hasSum_cotTerm hz))
  have hval : -(∑' n : ℕ, cotTerm z (2 * n)) + (π * cot (π * (z / 2)) - 1 / (z / 2)) / 2 =
      π / sin (π * z) - 1 / z := by
    rw [eq_sub_of_add_eq ht]
    let u := (π : ℂ) * (z / 2)
    have hd : π * z = 2 * u := by unfold u; ring
    have hs := sin_pi_mul_ne_zero hz
    rw [hd, sin_two_mul] at hs
    have hu := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
    have hv := right_ne_zero_of_mul hs
    have hz₀ := integerComplement.ne_zero hz
    rw [hd, cot, cot, sin_two_mul, cos_two_mul]
    change -(_ - (π * (cos u / sin u) - _) / 2) + (π * (cos u / sin u) - _) / 2 = _
    field_simp
    ring
  rw [← hval]
  apply HasSum.even_add_odd
  · refine he.hasSum.neg.congr_fun fun n ↦ ?_
    rw [cotTerm_identity hz, pow_add, Even.neg_pow (even_two.mul_right n), one_pow]
    push_cast
    rw [show (z + (2 * n + 1)) * (z - (2 * n + 1)) = -((2 * n + 1) ^ 2 - z ^ 2) by ring,
      div_neg]
    ring
  · refine ho.congr_fun fun n ↦ ?_
    rw [cotTerm_identity hz, pow_add, pow_add, Even.neg_pow (even_two.mul_right n), one_pow]
    push_cast
    rw [show (z + (2 * n + 1 + 1)) * (z - (2 * n + 1 + 1)) =
      -((2 * n + 1 + 1) ^ 2 - z ^ 2) by ring, div_neg]
    ring

/-- The regular part of the cosecant is analytic through the central pole,
with value zero there. -/
theorem analyticAt_inv_sin_sub_inv :
    AnalyticAt ℂ (fun z : ℂ ↦ (sin z)⁻¹ - z⁻¹) 0 := by
  have hs : Function.Odd sin := sin_neg
  simpa [Complex.deriv_sin] using hs.analyticAt_inv_sub
    analyticAt_sin (by simp [Complex.deriv_sin])

end Complex
