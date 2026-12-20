/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import LeanCert.Analysis.HadamardSupport.Analysis.Complex.DivisorConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Upper bounds for canonical products

Each elementary factor of genus m has an exponential majorant at every
real exponent strictly between m and m + 1, including the upper endpoint.
The constant is independent of the factor's argument. Summing the
corresponding inverse moment controls the entire product on every disk.
-/

public section
noncomputable section

open Set Real

/-- Exponential majorants for individual factors add in the exponent. -/
theorem HasProd.norm_le_exp_tsum {ι : Type*} {f : ι → ℂ} {p : ℂ} {a : ι → ℝ}
    (hp : HasProd f p) (ha : Summable a) (ha₀ : ∀ i, 0 ≤ a i)
    (hf : ∀ i, ‖f i‖ ≤ Real.exp (a i)) : ‖p‖ ≤ Real.exp (∑' i, a i) := by
  refine le_of_tendsto' hp.norm fun s ↦ ?_
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hf i)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  exact ha.sum_le_tsum _ (fun i _ ↦ ha₀ i)

namespace Complex

theorem exists_norm_weierstrassFactor_le {m : ℕ} {τ : ℝ} (hm : m < τ) (ht : τ ≤ m + 1) :
    ∃ K > 0, ∀ z : ℂ, ‖weierstrassFactor m z‖ ≤ Real.exp (K * ‖z‖ ^ τ) := by
  have ht₀ : 0 < τ := (Nat.cast_nonneg _).trans_lt hm
  let C := 3 ^ τ / τ + m * 2 ^ τ
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max 4 C, by positivity, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · simp [hz, weierstrassFactor_at_zero, Real.zero_rpow ht₀.ne']
  have hp := norm_pos_iff.mpr hz
  rcases le_total ‖z‖ (1/2) with h | h
  · have he : ‖z‖ ^ (m + 1) ≤ ‖z‖ ^ τ := by
      simpa only [← Nat.cast_add_one, Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_ge hp (by linarith) ht
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hb := norm_sub_norm_le (weierstrassFactor m z) 1
    rw [norm_one] at hb
    exact sub_le_iff_le_add.mp (hb.trans ((weierstrassFactor_sub_one_pow_bound h).trans
      (mul_le_mul (le_max_left _ _) he (by positivity) (by positivity))))
  have hu : 1 ≤ 2 * ‖z‖ := by linarith
  have h₁ : ‖1 - z‖ ≤ Real.exp (3 ^ τ / τ * ‖z‖ ^ τ) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, ← Real.log_le_iff_le_exp (by positivity)]
    refine (Real.log_le_rpow_div (by positivity) ht₀).trans ?_
    rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) hp.le]
    gcongr
    linarith
  have h₂ : (partialLogSum m z).re ≤ m * 2 ^ τ * ‖z‖ ^ τ := by
    refine (re_le_norm _).trans ((norm_partialLogSum_le_nat_mul_max_one_norm_pow m z).trans ?_)
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hp.le]
    refine mul_le_mul_of_nonneg_left (max_le (Real.one_le_rpow hu ht₀.le) ?_) (Nat.cast_nonneg _)
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hu hm.le)
    rw [Real.rpow_natCast]
    gcongr
    linarith
  rw [weierstrassFactor_def, norm_mul, norm_exp]
  refine (mul_le_mul h₁ (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right 4 C) (by positivity)

namespace Hadamard

/-- The sum of inverse powers of the nonzero divisor supplies a global
order bound for its canonical product. -/
theorem exists_bound_divisorCanonicalProduct {m : ℕ} {τ : ℝ} {f : ℂ → ℂ}
    (hm : m < τ) (ht : τ ≤ m + 1)
    (hs : Summable fun p : divisorZeroIndex₀ f univ ↦ ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
    (hts : Summable fun p : divisorZeroIndex₀ f univ ↦ ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) :
    ∃ C > 0, ∀ z, ‖divisorCanonicalProduct m f univ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
  obtain ⟨K, hK, he⟩ := exists_norm_weierstrassFactor_le hm ht
  let a (p : divisorZeroIndex₀ f univ) := ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ
  have ha : ∀ p, 0 ≤ a p := fun p ↦ by unfold a; positivity
  have hn : 0 ≤ ∑' p, a p := tsum_nonneg ha
  have ht₀ := (Nat.cast_nonneg _).trans hm.le
  refine ⟨K * (∑' p, a p) + 1, by positivity, fun z ↦ ?_⟩
  have hp := (hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ m f hs).hasProd (mem_univ z)
  have hb (p : divisorZeroIndex₀ f univ) :
      ‖weierstrassFactor m (z / divisorZeroIndex₀_val p)‖ ≤
        Real.exp (a p * (K * ‖z‖ ^ τ)) := by
    refine (he _).trans (le_of_eq ?_)
    rw [norm_div, div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (by positivity)]
    unfold a
    ring_nf
  refine (hp.norm_le_exp_tsum (hts.mul_right (K * ‖z‖ ^ τ))
    (fun p ↦ mul_nonneg (ha p) (by positivity)) hb).trans ?_
  rw [Real.exp_le_exp, tsum_mul_right, mul_left_comm, ← mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) ht₀)
    (by positivity) (by positivity)

end Hadamard
end Complex
