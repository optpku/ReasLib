/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LSeries.Lindelof
import ReasLib.NumberTheory.LSeries.ZeroHeatTrace
import ReasLib.NumberTheory.LSeries.RiemannHypothesis
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.PrimeErrorCriterion

/-!
# Critical-line consequences for growth, primes and zeros

The Dirichlet result at modulus one supplies the critical-line hypothesis.
The prime estimates use the fixed-width Mellin contour. The zero counts
use the same critical line and retain the existing multiplicity convention.
The underlying equivalences can all be imported independently of this file.
-/

open Filter Asymptotics
open scoped Chebyshev

namespace Chebyshev

theorem psi_sub_id_isLittleO_rpow {q : ℝ} (hq : 1 / 2 < q) :
    (ψ - id) =o[atTop] fun x : ℝ ↦ x ^ q :=
  riemannHypothesis.psi_sub_id_isLittleO_rpow hq

theorem theta_sub_id_isLittleO_rpow {q : ℝ} (hq : 1 / 2 < q) :
    (θ - id) =o[atTop] fun x : ℝ ↦ x ^ q :=
  (theta_iff_psi_isLittleO_rpow hq).mpr (psi_sub_id_isLittleO_rpow hq)

theorem theta_increment_isEquivalent_rpow {q : ℝ} (hq : 1 / 2 < q) :
    (fun x : ℝ ↦ θ (x + x ^ q) - θ x) ~[atTop] fun x ↦ x ^ q :=
  (riemannHypothesis.primes_in_intervals hq (Eventually.of_forall fun _ ↦ le_rfl)).1

end Chebyshev

theorem eventually_hasPrimeInInterval_rpow {q : ℝ} (hq : 1 / 2 < q) :
    ∀ᶠ x : ℝ in atTop, HasPrimeInInterval x (x ^ q) :=
  (riemannHypothesis.primes_in_intervals hq (Eventually.of_forall fun _ ↦ le_rfl)).2

theorem prime_gap_isLittleO_rpow {q : ℝ} (hq : 1 / 2 < q) :
    (fun n ↦ (nth_prime_gap n : ℝ)) =o[atTop] fun n ↦ (nth_prime n : ℝ) ^ q :=
  riemannHypothesis.prime_gap_isLittleO_rpow hq

namespace riemannZeta

/-- Uniform growth on a half-plane. Taking σ = 1/2 permits every
positive exponent. -/
theorem isLittleO_iteratedDeriv_rpow (n : ℕ) {σ ε : ℝ} (hε : 0 < ε) (hσ : 1/2 - σ < ε)
    {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (ht : Tendsto (fun i ↦ |(z i).im|) l atTop) (hz : ∀ᶠ i in l, σ ≤ (z i).re) :
    (fun i ↦ iteratedDeriv n riemannZeta (z i)) =o[l] fun i ↦ |(z i).im| ^ ε :=
  riemannHypothesis.isLittleO_iteratedDeriv_rpow n hε hσ ht hz

/-- Lindelöf's estimate in both directions on the critical line. -/
theorem lindelof {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ ↦ riemannZeta (1 / 2 + Complex.I * t)) =o[cocompact ℝ] fun t ↦ |t| ^ ε := by
  simpa using isLittleO_iteratedDeriv_rpow (z := fun t : ℝ ↦ 1 / 2 + Complex.I * t)
    (l := cocompact ℝ) (σ := 1 / 2) 0 hε (by simpa)
    (by simpa [← Real.norm_eq_abs] using (tendsto_norm_cocompact_atTop (E := ℝ)))
    (Eventually.of_forall fun _ ↦ by simp)

theorem RH_up_to_all (T : ℝ) : RH_up_to T :=
  riemannHypothesis_iff_RH_up_to.mp riemannHypothesis T

theorem classicalZeroFree_two : classicalZeroFree 2 :=
  riemannHypothesis.classicalZeroFree le_rfl

/-- Weighted sums over these rectangles vanish for both real and complex weights. -/
theorem zeroes_sum_eq_zero_of_half_le {α : Type*} [RCLike α] {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) (J : Set ℝ) (f : ℂ → α) :
    zeroes_sum (Set.Ioo σ 1) J f = 0 := by
  let _ := riemannHypothesis.zeroes_rect_isEmpty hσ J
  unfold zeroes_sum
  exact tsum_empty

/-- The left edge in the definition of `N'` is open, so equality at one half
is allowed. -/
theorem N'_eq_zero_of_half_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (T : ℝ) : N' σ T = 0 :=
  zeroes_sum_eq_zero_of_half_le hσ (Set.Ioo 0 T) (1 : ℂ → ℝ)

/-- Moving the left edge anywhere below one half retains all positive-height zeros. -/
theorem N'_eq_N_of_lt_half {σ : ℝ} (hσ : σ < 1 / 2) (T : ℝ) : N' σ T = N T := by
  apply N'_eq_N_of_re_gt
  intro s hz hi
  rw [LFunction_eq_zero_re.zeta (re_mem_Ioo_of_zero_of_im_ne_zero hz hi.1.ne') hz]
  exact hσ

/-- The open left edge makes the density counting function a step
function of the real-part cutoff, even at exactly one half. -/
theorem N'_eq_ite (σ T : ℝ) : N' σ T = if σ < 1 / 2 then N T else 0 := by
  split
  · exact N'_eq_N_of_lt_half ‹_› T
  · exact N'_eq_zero_of_half_le (le_of_not_gt ‹_›) T

end riemannZeta

/-- The multiplicity-weighted height sum, by the critical-line criterion. -/
theorem riemannZeta.tsum_height :
    (∑' ρ : riemannZeta.NontrivialZero, (riemannZeta.order ρ : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) =
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) :=
  riemannHypothesis_iff_tsum_height.mp riemannHypothesis

open scoped InnerProductSpace in
/-- In every orthonormal basis, the diagonal of the zero heat semigroup
sums to the prime and Gamma expression. -/
theorem riemannZeta.hasSum_heatTrace {κ : Type*} (d : HilbertBasis κ ℝ riemannZeta.ZeroSpace)
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun i ↦ ⟪d i, riemannZeta.zeroHeatSemigroup t (d i)⟫_ℝ)
      (riemannZeta.heatExpression t) :=
  (riemannHypothesis_iff_heatTrace d).mp riemannHypothesis t ht
