/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.PrimeAsymptotics
import ReasLib.NumberTheory.LSeries.CriticalLine
import ReasLib.NumberTheory.LSeries.ZetaChebyshev
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.PNTAnalysis

/-!
# Critical-line criteria for the Chebyshev functions

A fixed strip gives a power saving. Every exponent strictly above one half
is admissible, and the contribution of higher prime powers is negligible
at all these scales.
-/

open Filter Asymptotics Real Set
open scoped Chebyshev

/-- A fixed width in the contour estimate yields a power error with
any strictly smaller saving. -/
theorem riemannZeta.LogDerivRegion.psi_sub_id_isLittleO_rpow {A m q : ℝ}
    (h : riemannZeta.LogDerivRegion A 0 m) (hq : 1 - A < q) :
    (ψ - id) =o[atTop] fun x : ℝ ↦ x ^ q := by
  have hc : 1 - q < (2 * A) ^ (1 / (1 + 0 : ℝ)) / 2 := by
    simp only [add_zero, div_one, Real.rpow_one]
    linarith
  refine (h.psi_sub_id_isLittleO hc).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [add_zero, div_one, Real.rpow_one, Real.rpow_def_of_pos hx]
  conv_lhs => lhs; rw [← Real.exp_log hx]
  rw [← Real.exp_add]
  ring_nf

theorem RiemannHypothesis.psi_sub_id_isLittleO_rpow (h : RiemannHypothesis)
    {q : ℝ} (hq : 1 / 2 < q) : (ψ - id) =o[atTop] fun x : ℝ ↦ x ^ q := by
  obtain ⟨A, hA, hA'⟩ := exists_between
    (show max 0 (1 - q) < 1 / 2 by apply max_lt <;> linarith)
  obtain ⟨_, _, hreg⟩ := h.logDerivRegion ⟨(le_max_left ..).trans_lt hA, hA'⟩
  exact hreg.psi_sub_id_isLittleO_rpow
    (by linarith [show 1 - q ≤ max 0 (1 - q) from le_max_right ..])

/-- Power bounds for the second Chebyshev function throughout the open
range above one half suffice to recover the critical line. -/
theorem riemannHypothesis_iff_psi_isBigO_rpow :
    RiemannHypothesis ↔ ∀ q : ℝ, 1 / 2 < q → (ψ - id) =O[atTop] fun x : ℝ ↦ x ^ q := by
  refine ⟨fun h _ hq ↦ (h.psi_sub_id_isLittleO_rpow hq).isBigO, fun h ↦ ?_⟩
  apply riemannHypothesis_iff_nonvanishing.mpr
  intro s hs
  obtain ⟨q, hq, hqs⟩ := exists_between hs
  exact riemannZeta.ne_zero_of_psi_sub_id_isBigO (h q hq) hqs

theorem riemannHypothesis_iff_psi_isLittleO_rpow :
    RiemannHypothesis ↔ ∀ q : ℝ, 1 / 2 < q → (ψ - id) =o[atTop] fun x : ℝ ↦ x ^ q :=
  ⟨fun h _ ↦ h.psi_sub_id_isLittleO_rpow, fun h ↦
    riemannHypothesis_iff_psi_isBigO_rpow.mpr fun q hq ↦ (h q hq).isBigO⟩

/-- The prime-only version needs no assumption on the higher prime powers. -/
theorem riemannHypothesis_iff_theta_isLittleO_rpow :
    RiemannHypothesis ↔ ∀ q : ℝ, 1 / 2 < q → (θ - id) =o[atTop] fun x : ℝ ↦ x ^ q := by
  rw [riemannHypothesis_iff_psi_isLittleO_rpow]
  exact forall_congr' fun _ ↦ forall_congr' fun h ↦ (Chebyshev.theta_iff_psi_isLittleO_rpow h).symm

namespace RiemannHypothesis

/-- The length can oscillate and need not remain small relative to x. -/
theorem primes_in_intervals (h : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 < q)
    {u : ℝ → ℝ} (hu : ∀ᶠ x in atTop, x ^ q ≤ u x) :
    (fun x ↦ θ (x + u x) - θ x) ~[atTop] u ∧
    ∀ᶠ x in atTop, HasPrimeInInterval x (u x) := by
  have hr : 1 / 2 < min q 1 := lt_min hq (by norm_num)
  have hh : ∀ᶠ x in atTop, x ^ min q 1 ≤ u x := by
    filter_upwards [hu, eventually_ge_atTop (1 : ℝ)] with x hx he
    exact (rpow_le_rpow_of_exponent_le he (min_le_left ..)).trans hx
  have hp : ∀ᶠ x in atTop, 0 < u x := by
    filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with x hx he
    exact (rpow_pos_of_pos he _).trans_le hx
  have ho : (fun x : ℝ ↦ x ^ min q 1) =O[atTop] u := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hh, hp, eventually_ge_atTop (0 : ℝ)] with x hx he hn
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn _), Real.norm_of_nonneg he.le]
  exact Chebyshev.theta_increment_of_isLittleO
    (riemannHypothesis_iff_theta_isLittleO_rpow.mp h _ hr) hp ho
    (ho.rpow_add ⟨by linarith, min_le_right ..⟩ hp)

/-- Consecutive prime gaps are negligible at every power above one half. -/
theorem prime_gap_isLittleO_rpow (h : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 < q) :
    (fun n ↦ (nth_prime_gap n : ℝ)) =o[atTop] fun n ↦ (nth_prime n : ℝ) ^ q := by
  have hr : 1 / 2 < min q 1 := lt_min hq (by norm_num)
  refine (Chebyshev.prime_gap_isLittleO_of_theta
    (riemannHypothesis_iff_theta_isLittleO_rpow.mp h _ hr)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ rpow_pos_of_pos hx _)
    (fun hp ho ↦ ho.rpow_add ⟨by linarith, min_le_right ..⟩ hp)).trans_isBigO ?_
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_nth_prime_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hp : (1 : ℝ) ≤ nth_prime n := Nat.one_le_cast.mpr hn
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hp (min_le_left ..)

end RiemannHypothesis
