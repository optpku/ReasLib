/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import LeanCert.Analysis.HadamardSupport.Analysis.Complex.HadamardFactorization
public import ReasLib.Analysis.Complex.ValueDistribution.LogCounting
public import ReasLib.Analysis.PSeries.Counting
public import ReasLib.Topology.Algebra.InfiniteSum.Multiplicity
public import LeanCert.Analysis.HadamardSupport.Analysis.Meromorphic.DivisorHolomorphic

/-!
# Summability of the nonzero divisor

First apply the general counting criterion to the mass on the base
space. Multiplicity then expands into equal terms in finite fibers.
No enumeration or separation from the origin is required.
-/

public section
open Function Function.locallyFinsuppWithin Set Real

theorem Function.locallyFinsuppWithin.summable_mul_inv_rpow
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {D : locallyFinsupp E ℤ} {C ρ τ : ℝ} (hD : 0 ≤ D)
    (hρ : 0 ≤ ρ) (ht : ρ < τ) (hb : ∀ R ≥ 1, massClosedBall₀ D R ≤ C * R ^ ρ) :
    Summable (fun z ↦ (D z : ℝ) * ‖z‖⁻¹ ^ τ) := by
  refine Real.summable_mul_inv_rpow_of_sum_le (r := norm) (w := fun z ↦ (D z : ℝ))
    (fun z ↦ norm_nonneg z) (fun z ↦ by exact_mod_cast hD z) hρ ht (supportBall₀ D)
    (fun R _ z hw hz h ↦ ?_) hb
  exact mem_supportBall₀.mpr ⟨norm_pos_iff.mp hz, h.trans (le_abs_self _), by exact_mod_cast hw⟩

namespace Complex.Hadamard

variable {f : ℂ → ℂ} {ρ τ : ℝ}

/-- A bound on the logarithm of an entire function implies absolute
convergence of all higher inverse moments, with multiplicities. -/
theorem summable_order_mul_inv_rpow_of_growth (hρ : 0 ≤ ρ) (ht : ρ < τ)
    (hf : Differentiable ℂ f)
    (hg : ∃ A > 0, ∀ z, Real.log (1 + ‖f z‖) ≤ A * (1 + ‖z‖) ^ ρ) :
    Summable (fun z ↦ (MeromorphicOn.divisor f univ z : ℝ) * ‖z‖⁻¹ ^ τ) := by
  obtain ⟨A, hA, ha⟩ := hg
  let K := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  refine Function.locallyFinsuppWithin.summable_mul_inv_rpow
    (C := (A * 3 ^ ρ + K) / Real.log 2) hf.divisor_nonneg hρ ht fun R hR ↦ ?_
  have hr : 0 < R := zero_lt_one.trans_le hR
  have h := massClosedBall₀_divisor_le_of_log_growth (g := fun x ↦ A * (1 + x) ^ ρ) hf ha hR
  rw [abs_of_pos (by positivity : 0 < 2 * R)] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div, add_mul, mul_assoc A, ← Real.mul_rpow (by norm_num) hr.le]
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) hρ) hA.le)
      (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hR hρ)))
    (log_pos one_lt_two).le

theorem summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (hρ : 0 ≤ ρ) (ht : ρ < τ)
    (hf : Differentiable ℂ f)
    (hg : ∃ A > 0, ∀ z, Real.log (1 + ‖f z‖) ≤ A * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f univ ↦ ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
  let D := MeromorphicOn.divisor f univ
  have h : Summable (fun p : Σ z, Fin (D z).toNat ↦ ‖p.1‖⁻¹ ^ τ) := by
    refine (Real.summable_sigma_fin_iff (a := fun z : ℂ ↦ ‖z‖⁻¹ ^ τ) (fun _ ↦ by positivity)).mpr ?_
    refine (summable_order_mul_inv_rpow_of_growth hρ ht hf hg).congr fun z ↦ ?_
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (show 0 ≤ D z from hf.divisor_nonneg z)]
  exact h.subtype (fun p ↦ p.1 ≠ 0)

theorem summable_norm_inv_pow_divisorZeroIndex₀_of_growth (hρ : 0 ≤ ρ)
    (hf : Differentiable ℂ f)
    (hg : ∃ A > 0, ∀ z, Real.log (1 + ‖f z‖) ≤ A * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f univ ↦ ‖divisorZeroIndex₀_val p‖⁻¹ ^ (⌊ρ⌋₊ + 1)) := by
  simpa only [← Nat.cast_add_one, Real.rpow_natCast] using
    summable_norm_inv_rpow_divisorZeroIndex₀_of_growth hρ (Nat.lt_floor_add_one ρ) hf hg

end Complex.Hadamard
