/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import ReasLib.MeasureTheory.Measure.Stieltjes.Sums

/-!
# Stieltjes integration against the Chebyshev functions

Both Chebyshev measures are discrete. The identity for sums over primes
is the Stieltjes form of Rosser and Schoenfeld, equation (4.13).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Finset
open ArithmeticFunction hiding log

namespace Chebyshev

def thetaStieltjes : StieltjesFunction ℝ :=
  .ofNatSum (fun n ↦ if n.Prime then log n else 0) fun n ↦ by
    by_cases h : n.Prime
    · simpa [h] using h.log_pos.le
    · simp [h]

def psiStieltjes : StieltjesFunction ℝ :=
  .ofNatSum (fun n ↦ Λ n) fun n ↦ by simp

@[simp] theorem thetaStieltjes_apply (x : ℝ) : thetaStieltjes x = θ x := by
  simp [thetaStieltjes, StieltjesFunction.ofNatSum, theta, sum_filter]

@[simp] theorem psiStieltjes_apply (x : ℝ) : psiStieltjes x = ψ x := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_Iic_psi (f : ℝ → E) (x : ℝ) :
    ∫ t in Set.Iic x, f t ∂psiStieltjes.measure =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n • f n :=
  StieltjesFunction.integral_Iic_ofNatSum _ f x

theorem integral_Iic_theta (f : ℝ → E) (x : ℝ) :
    ∫ t in Set.Iic x, f t ∂thetaStieltjes.measure =
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p • f p := by
  rw [thetaStieltjes, StieltjesFunction.integral_Iic_ofNatSum, sum_filter]
  simp [ite_smul]

theorem integral_Icc_theta (f : ℝ → E) (x : ℝ) :
    ∫ t in Set.Icc 2 x, f t ∂thetaStieltjes.measure =
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p • f p := by
  rw [thetaStieltjes, StieltjesFunction.integral_Icc_ofNatSum, sum_filter, sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n.Prime
  · simp [hn, show (2 : ℝ) ≤ n by exact_mod_cast hn.two_le]
  · simp [hn]

theorem sum_primes_eq_integral (f : ℝ → ℝ) (x : ℝ) :
    ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, f p =
      ∫ y in Set.Icc 2 x, f y / log y ∂thetaStieltjes.measure := by
  rw [integral_Icc_theta]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp := (mem_filter.mp hp).2
  simp [smul_eq_mul, hp.log_ne_zero, mul_div_cancel₀]

variable {f : ℝ → ℝ} {x : ℝ}

/-- Integration by parts against the Chebyshev measure. -/
theorem integral_Icc_theta_by_parts (hx : 2 ≤ x)
    (hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t)
    (hd : IntervalIntegrable (deriv f) volume 2 x) :
    ∫ t in Set.Icc 2 x, f t ∂thetaStieltjes.measure =
      f x * θ x - ∫ t in 2..x, θ t * deriv f t := by
  let a (n : ℕ) := if n.Prime then log n else 0
  have ha (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, a n = θ t := by rw [theta_eq_sum_Icc, sum_filter]
  have h := sum_mul_eq_sub_integral_mul₁ a (f := f) (by simp [a]) (by simp [a]) x hf
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hd)
  rw [ha, ← intervalIntegral.integral_of_le hx] at h
  simp_rw [ha, mul_comm (deriv f _)] at h
  rw [integral_Icc_theta, ← h, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp [a, sum_filter, mul_ite, mul_comm]

/-- Subtracting the Lebesgue integral isolates the oscillation of theta. -/
theorem integral_Icc_theta_sub_integral (hx : 2 ≤ x)
    (hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t)
    (hd : IntervalIntegrable (deriv f) volume 2 x) :
    (∫ t in Set.Icc 2 x, f t ∂thetaStieltjes.measure) - (∫ t in 2..x, f t) =
      2 * f 2 + (θ x - x) * f x - ∫ t in 2..x, (θ t - t) * deriv f t := by
  have hi : IntervalIntegrable (fun t ↦ θ t * deriv f t) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx] at hd ⊢
    simp_rw [mul_comm (θ _), theta_eq_sum_Icc, sum_filter]
    exact integrableOn_mul_sum_Icc _ zero_le_two hd
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := id) (v := f)
    (u' := fun _ ↦ 1) (v' := deriv f) (fun t _ ↦ hasDerivAt_id t)
    (fun t ht ↦ (hf t (Set.uIcc_of_le hx ▸ ht)).hasDerivAt)
    intervalIntegrable_const hd
  simp only [id_eq, one_mul] at h
  rw [integral_Icc_theta_by_parts hx hf hd]
  simp_rw [sub_mul (θ _)]
  have hit : IntervalIntegrable (fun t ↦ t * deriv f t) volume 2 x :=
    hd.continuousOn_mul (show ContinuousOn (fun t : ℝ ↦ t) _ from continuousOn_id)
  rw [intervalIntegral.integral_sub hi hit, h]
  ring

/-- The constant term in the asymptotic formula for a weighted sum over primes. -/
def weightedPrimeConstant (f : ℝ → ℝ) : ℝ :=
  2 * f 2 - ∫ t in Set.Ioi 2, (θ t - t) * deriv f t

/-- A convergent error integral gives the exact remainder for every upper limit. -/
theorem integral_Icc_theta_sub_main (hx : 2 ≤ x)
    (hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t)
    (hd : IntervalIntegrable (deriv f) volume 2 x)
    (hi : IntegrableOn (fun t ↦ (θ t - t) * deriv f t) (Set.Ioi 2)) :
    (∫ t in Set.Icc 2 x, f t ∂thetaStieltjes.measure) - (∫ t in 2..x, f t) -
      weightedPrimeConstant f = (θ x - x) * f x + ∫ t in Set.Ioi x, (θ t - t) * deriv f t := by
  rw [integral_Icc_theta_sub_integral hx hf hd, weightedPrimeConstant,
    ← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Set.Ioi_subset_Ioi hx))]
  ring

end Chebyshev
