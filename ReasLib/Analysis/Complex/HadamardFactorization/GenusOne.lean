/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Complex.HadamardFactorization.Order
public import LeanCert.Analysis.HadamardSupport.Analysis.Complex.DivisorConvergence
public import LeanCert.Analysis.HadamardSupport.Analysis.Complex.Divisor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Normalization of the genus-one Hadamard product

When the origin is regular and nonzero, both constants in the exponential
factor are intrinsic. Its value is `f 0` and its logarithmic derivative is
`logDeriv f 0`. The zero series converges unconditionally.
-/

@[expose] public section

noncomputable section

open Set

namespace Complex.Hadamard.EntireOfOrderAtMost

variable {f : ℂ → ℂ} (h : EntireOfOrderAtMost 1 f) (h₀ : f 0 ≠ 0)

include h h₀

private theorem exists_factorization :
    ∃ b : ℂ, ∀ z : ℂ,
      f z = f 0 * exp (b * z) * divisorCanonicalProduct 1 f univ z := by
  obtain ⟨P, hp, hf⟩ := hadamard_factorization_of_order zero_le_one ⟨0, h₀⟩ h
  have ho : analyticOrderNatAt f 0 = 0 :=
    by_contra fun hn ↦ h₀ (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
  simp only [Nat.floor_one, Nat.cast_one, ho, pow_zero, mul_one] at hp hf
  have he : ∀ z : ℂ, f z =
      exp (P.coeff 1 * z + P.coeff 0) * divisorCanonicalProduct 1 f univ z := by
    intro z
    rw [hf z]
    congr 2
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hp]
    simp
  refine ⟨P.coeff 1, fun z ↦ ?_⟩
  rw [he z, he 0, divisorCanonicalProduct_zero, mul_zero, zero_add, mul_one, exp_add, mul_comm (exp (_ * z))]

private theorem hasSum_of_factorization {b : ℂ} (hf : ∀ w : ℂ,
    f w = f 0 * exp (b * w) * divisorCanonicalProduct 1 f univ w)
    {z : ℂ} (hz : f z ≠ 0) :
    HasSum (fun i : divisorZeroIndex₀ f univ ↦
      1 / (z - divisorZeroIndex₀_val i) + 1 / divisorZeroIndex₀_val i) (logDeriv f z - b) := by
  have hn : ∀ i : divisorZeroIndex₀ f univ, z ≠ divisorZeroIndex₀_val i := by
    rintro i rfl
    exact hz (zero_of_mem_divisor_support h.differentiable (divisorZeroIndex₀_val_mem_divisor_support i))
  have hs : Summable (fun i : divisorZeroIndex₀ f univ ↦ ‖divisorZeroIndex₀_val i‖⁻¹ ^ (2 : ℕ)) := by
    simpa using h.summable_norm_inv_pow_divisorZeroIndex₀ zero_le_one
  let G := divisorCanonicalProduct 1 f univ
  have hd : DifferentiableAt ℂ G z :=
    differentiableAt_divisorCanonicalProduct_univ 1 f hs z
  have hG : G z ≠ 0 := divisorCanonicalProduct_ne_zero_of_forall_ne 1 f hs hn
  have hl : logDeriv f z = b + logDeriv G z := by
    have he : f = (fun w ↦ f 0 * exp (b * w)) * G := funext hf
    calc
      logDeriv f z = logDeriv ((fun w ↦ f 0 * exp (b * w)) * G) z := congrArg (logDeriv · z) he
      _ = b + logDeriv G z := by
        rw [logDeriv_mul (f := fun w ↦ f 0 * exp (b * w)) z (mul_ne_zero h₀ (exp_ne_zero _)) hG (by fun_prop) hd,
          logDeriv_const_mul z _ h₀]
        change logDeriv (exp ∘ (fun w : ℂ ↦ b * w)) z + _ = _
        rw [logDeriv_comp (g := fun w : ℂ ↦ b * w) (x := z)
          (hasDerivAt_exp _).differentiableAt (by fun_prop)]
        simp
  rw [hl, add_sub_cancel_left, show logDeriv G z = _ from
    logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne hs hn]
  exact (summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hs hn).hasSum

/-- The genus-one product with its exponential factor fixed by the first jet. -/
theorem factorization_one (z : ℂ) :
    f z = f 0 * exp (logDeriv f 0 * z) * divisorCanonicalProduct 1 f univ z := by
  obtain ⟨b, hb⟩ := h.exists_factorization h₀
  have he := (h.hasSum_of_factorization h₀ hb h₀).tsum_eq
  simp [div_neg] at he
  rw [sub_eq_zero.mp he.symm, hb z]

/-- Partial fractions at an arbitrary point off the zero set. -/
theorem hasSum_logDeriv {z : ℂ} (hz : f z ≠ 0) :
    HasSum (fun i : divisorZeroIndex₀ f univ ↦
      1 / (z - divisorZeroIndex₀_val i) + 1 / divisorZeroIndex₀_val i)
      (logDeriv f z - logDeriv f 0) :=
  h.hasSum_of_factorization h₀ (h.factorization_one h₀) hz

end Complex.Hadamard.EntireOfOrderAtMost

namespace Complex

/-- Opposite factors cancel their two exponential corrections. -/
theorem weierstrassFactor_one_pair (z : ℂ) :
    weierstrassFactor 1 z * weierstrassFactor 1 (-z) = 1 - z ^ 2 := by
  simp only [weierstrassFactor_def, partialLogSum_eq_sum, Finset.sum_range_one,
    zero_add, Nat.cast_zero, pow_one, div_one]
  rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero]
  ring

/-- Normalize a pair of zeros at an arbitrary basepoint. -/
theorem weierstrassFactor_one_pair_div {a : ℂ} (ha : a ≠ 0) (u z : ℂ) :
    (weierstrassFactor 1 (z / a) * weierstrassFactor 1 (z / -a)) /
      (weierstrassFactor 1 (u / a) * weierstrassFactor 1 (u / -a)) =
        (a ^ 2 - z ^ 2) / (a ^ 2 - u ^ 2) := by
  rw [div_neg, div_neg, weierstrassFactor_one_pair, weierstrassFactor_one_pair,
    div_pow, div_pow, ← div_self (pow_ne_zero 2 ha), ← sub_div, ← sub_div,
    div_div_div_cancel_right₀ (pow_ne_zero 2 ha)]

/-- Finite truncation of the logarithmic derivative of a symmetric
genus-one product. Repeated values of `a` retain their multiplicities. -/
theorem logDeriv_prod_pair {ι : Type*} (s : Finset ι) (a : ι → ℂ) {u z : ℂ}
    (hu : ∀ i ∈ s, a i ^ 2 ≠ u ^ 2) (hz : ∀ i ∈ s, a i ^ 2 ≠ z ^ 2) :
    logDeriv (∏ i ∈ s, fun w : ℂ ↦ (a i ^ 2 - w ^ 2) / (a i ^ 2 - u ^ 2)) z =
      ∑ i ∈ s, 2 * z / (z ^ 2 - a i ^ 2) := by
  rw [logDeriv_prod]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hd := sub_ne_zero.mpr (hu i hi)
    rw [logDeriv_apply]
    rw [show deriv (fun w : ℂ ↦ (a i ^ 2 - w ^ 2) / (a i ^ 2 - u ^ 2)) z =
      (-2 * z) / (a i ^ 2 - u ^ 2) by simp]
    rw [div_div_div_cancel_right₀ hd, ← neg_div_neg_eq, neg_sub]
    ring
  · exact fun i hi ↦ div_ne_zero (sub_ne_zero.mpr (hz i hi)) (sub_ne_zero.mpr (hu i hi))
  · intro i _
    fun_prop

end Complex
