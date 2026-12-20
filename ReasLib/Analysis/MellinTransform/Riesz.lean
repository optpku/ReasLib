/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Asymptotics.Compact
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Riesz means and Perron kernels

The Mellin transform of the truncated power of order n is the beta
integral with second argument n+1. Its vertical decay is exact and uniform
for real parts in compact sets. Positive order makes the inverse absolutely
convergent, including at the endpoint of the weight.
-/

@[expose] public section
noncomputable section

open Complex Asymptotics Filter MeasureTheory Set Topology
open scoped Real

namespace Perron

def weight (n : ℕ) (x : ℝ) : ℂ := (max (1 - x) 0 : ℝ) ^ n

def kernel (n : ℕ) (s : ℂ) : ℂ :=
  n.factorial / ∏ j ∈ Finset.range (n + 1), (s + j)

variable {n : ℕ} {s : ℂ} {σ x : ℝ}

theorem continuous_weight (n : ℕ) : Continuous (weight n) := by
  unfold weight
  fun_prop

private theorem integrand_eq (hn : 0 < n) (s : ℂ) :
    (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • weight n t) =
      (Iic (1 : ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (1 - (t : ℂ)) ^ n) := by
  ext t
  by_cases ht : t ≤ 1
  · simp [weight, ht]
  · simp [weight, max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)), ht, zero_pow hn.ne']

theorem mellinConvergent_weight (hn : 0 < n) (hs : 0 < s.re) :
    MellinConvergent (weight n) s := by
  rw [MellinConvergent, integrand_eq hn, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet]
  have h := betaIntegral_convergent (u := s) (v := n + 1) hs (by simp; positivity)
  simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, inter_comm (Iic _), Ioi_inter_Iic] using h

theorem mellin_weight (hn : 0 < n) (hs : 0 < s.re) :
    mellin (weight n) s = kernel n s := by
  rw [mellin, integrand_eq hn, setIntegral_indicator measurableSet_Iic, kernel,
    ← betaIntegral_eval_nat_add_one_right hs, betaIntegral,
    intervalIntegral.integral_of_le zero_le_one]
  simp [Ioi_inter_Iic]

@[simp] theorem kernel_one (s : ℂ) : kernel 1 s = 1 / (s * (s + 1)) := by
  simp [kernel, Finset.prod_range_succ]

theorem kernel_succ (n : ℕ) (s : ℂ) :
    kernel (n+1) s = (n + 1) * kernel n s / (s + (n + 1)) := by
  simp [kernel, Nat.factorial_succ, Finset.prod_range_succ _ (n+1), div_div, mul_div_assoc]

/-- Both coordinates may vary along the filter. -/
theorem isTheta_of_tendsto {ι : Type*} {l : Filter ι} {a t : ι → ℝ} {K : Set ℝ}
    (n : ℕ) (hx : 0 < x) (hK : IsCompact K) (ha : ∀ᶠ i in l, a i ∈ K)
    (ht : Tendsto t l (cocompact ℝ)) :
    (fun i ↦ (x : ℂ) ^ ((a i : ℂ) + t i * I) * kernel n (a i + t i * I))
      =Θ[l] fun i ↦ (t i ^ (n+1))⁻¹ := by
  have hn := tendsto_norm_cocompact_atTop.comp ht
  have hi : (fun i ↦ (t i : ℂ) * I) =Θ[l] t :=
    IsTheta.of_norm_eventuallyEq_norm (by simp)
  have hc {c : ℂ} : (fun _ ↦ c) =o[l] t := isLittleO_const_left.mpr (.inr hn)
  have hz : (fun i ↦ (a i : ℂ) + t i * I) =Θ[l] t :=
    ((continuous_ofReal.continuousOn.isBigO_one_of_eventually_mem hK ha).trans_isLittleO
      (isLittleO_const_left.mpr (.inr hn))).add_isTheta hi
  have hp (m : ℕ) :
      (fun i ↦ ∏ j ∈ Finset.range m, ((a i : ℂ) + t i * I + j)) =Θ[l]
        fun i ↦ t i ^ m := by
    induction m with
    | zero => simp; exact isTheta_const_const one_ne_zero one_ne_zero
    | succ m ih =>
      simp only [Finset.prod_range_succ, pow_succ]
      exact ih.mul (hz.add_isLittleO hc)
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [kernel, ← mul_div_assoc, mul_comm _ (n.factorial : ℂ), ← one_div]
  refine IsTheta.div (IsTheta.const_mul_left hfac (isTheta_norm_left.mp ?_)) (hp _)
  have hb := (continuousOn_const.rpow continuousOn_id (s := K)
        (fun _ _ ↦ Or.inl (abs_pos_of_pos hx).ne')).isTheta_one_of_eventually_mem hK ha
        (fun i _ ↦ (Real.rpow_pos_of_pos (abs_pos_of_pos hx) i).ne')
  simpa [Complex.norm_cpow_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), arg_ofReal_of_nonneg hx.le]
      using hb

theorem verticalIntegrable_kernel (hn : 0 < n) (hs : 0 < σ) :
    VerticalIntegrable (kernel n) σ := by
  have hc : Continuous (fun t : ℝ ↦ kernel n (σ + t * I)) := by
    refine continuous_const.div (by fun_prop) fun t ↦ Finset.prod_ne_zero_iff.mpr fun j _ e ↦ ?_
    have hh : 0 < (σ + t * I + (j : ℂ)).re := by simp; positivity
    simp [e] at hh
  have ht := isTheta_of_tendsto (a := fun _ : ℝ ↦ σ) n zero_lt_one isCompact_singleton
    (Eventually.of_forall fun _ ↦ mem_singleton σ)
    (show Tendsto (@id ℝ) (cocompact ℝ) (cocompact ℝ) from tendsto_id)
  simp only [id_eq, ofReal_one, one_cpow, one_mul] at ht
  refine hc.locallyIntegrable.integrable_of_isBigO_cocompact (ht.isBigO.trans ?_)
    (integrable_inv_one_add_sq.integrableAtFilter _)
  refine IsBigO.of_bound 2 ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)] with t h
  rw [norm_inv, norm_pow, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t^2),
    show t ^ 2 = ‖t‖ ^ 2 by simp]
  have hp := pow_le_pow_right₀ h (show 2 ≤ n+1 by omega)
  have ht : 0 < ‖t‖ := one_pos.trans_le h
  field_simp
  nlinarith

theorem verticalIntegrable_mellin_weight (hn : 0 < n) (hs : 0 < σ) :
    VerticalIntegrable (mellin (weight n)) σ := by
  unfold VerticalIntegrable
  exact (verticalIntegrable_kernel hn hs).congr <| Eventually.of_forall fun t ↦
    (mellin_weight hn (by simp [hs])).symm

/-- Inverting the kernel gives the truncated power, including x = 1. -/
theorem integral_kernel (hn : 0 < n) (hs : 0 < σ) (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ,
      (x : ℂ) ^ ((σ : ℂ) + t * I) * kernel n (σ + t * I)) = weight n x⁻¹ := by
  have h := mellinInv_mellin_eq σ (weight n) (inv_pos.mpr hx)
    (mellinConvergent_weight hn (by simpa using hs))
    (verticalIntegrable_mellin_weight hn hs) (continuous_weight n).continuousAt
  rw [mellinInv, Complex.real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat] at h
  refine Eq.trans ?_ h
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [mellin_weight hn (by simp [hs]), smul_eq_mul, ofReal_inv, cpow_neg,
    inv_cpow_ofReal_nonneg hx.le, inv_inv]

/-- First-order Perron formula. -/
theorem integral_div_mul_add_one (hs : 0 < σ) (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ,
      (x : ℂ) ^ ((σ : ℂ) + t * I) / ((σ + t * I) * (σ + t * I + 1))) =
      ((max (1 - 1/x) 0 : ℝ) : ℂ) := by
  simpa [weight, div_eq_mul_inv] using integral_kernel (n := 1) one_pos hs hx

end Perron
