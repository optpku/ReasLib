/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Tauberian.WienerIkehara
import ReasLib.NumberTheory.LogarithmicIntegral.PrimeCounting
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Logarithmic prime density with a filter

For any thinning of the natural numbers, removing higher prime powers costs at
most the full nonnegative error ψ − θ. This allows the same transfer from
von Mangoldt averages to weighted prime counts for every residue class.
-/

open Filter Asymptotics Real Finset
open ArithmeticFunction hiding log
open scoped Chebyshev

theorem Chebyshev.norm_sum_vonMangoldt_sub_primes_le
    (P : ℕ → Prop) [DecidablePred P] (x : ℝ) :
    ‖(∑ n ∈ Iic ⌊x⌋₊, if P n then Λ n else 0) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, if P p then log p else 0‖ ≤ ψ x - θ x := by
  rw [psi_eq_sum_Icc, theta_eq_sum_Icc, Nat.primesLE_eq_filter_Icc_zero, Iic_eq_Icc,
    Nat.bot_eq_zero, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  by_cases hn : n.Prime
  · simp [hn, vonMangoldt_apply_prime hn]
  · have h : 0 ≤ Λ n := vonMangoldt_nonneg
    by_cases hp : P n <;> simp [hn, hp, abs_of_nonneg h, h]

/-- Pass from an average on a half-open integer interval to an asymptotic
on a closed real interval. -/
theorem Filter.Tendsto.isEquivalent_sum_Iic_floor {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, f k) / n) atTop (nhds c)) (hc : c ≠ 0) :
    (fun x : ℝ ↦ ∑ k ∈ Iic ⌊x⌋₊, f k) ~[atTop] fun x ↦ x * c := by
  have hnat : (fun n : ℕ ↦ ∑ k ∈ range n, f k) ~[atTop] fun n ↦ (n : ℝ) * c := by
    apply isEquivalent_of_tendsto_one
    simpa only [← div_mul_eq_div_div, div_self hc] using! h.div_const c
  have hfloor := hnat.comp_tendsto
    ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
  have hidx := (isEquivalent_nat_floor (R := ℝ)).add_isLittleO (isLittleO_const_id_atTop 1)
  simp only [Function.comp_def, Nat.range_succ_eq_Icc_zero, Nat.cast_add, Nat.cast_one] at hfloor
  simp only [Iic_eq_Icc, Nat.bot_eq_zero]
  exact hfloor.trans (hidx.mul IsEquivalent.refl)

theorem Chebyshev.sum_primes_isEquivalent_of_vonMangoldt
    (P : ℕ → Prop) [DecidablePred P] {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, if P k then Λ k else 0) / n)
      atTop (nhds c)) (hc : c ≠ 0) :
    (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, if P p then log p else 0) ~[atTop]
      fun x ↦ x * c := by
  have hψ := h.isEquivalent_sum_Iic_floor hc
  have he : (fun x : ℝ ↦ (∑ n ∈ Iic ⌊x⌋₊, if P n then Λ n else 0) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, if P p then log p else 0) =O[atTop] (ψ - θ) :=
    isBigO_of_le _ (fun x ↦ (norm_sum_vonMangoldt_sub_primes_le P x).trans (le_norm_self _))
  have hs : sqrt =o[atTop] (id : ℝ → ℝ) := by
    simpa only [← sqrt_eq_rpow, Real.rpow_one] using!
      Real.isLittleO_rpow_of_lt (show (1 : ℝ) / 2 < 1 by norm_num)
  have he' := (he.trans isBigO_psi_sub_theta_sqrt).trans_isLittleO hs
  have he'' : (fun x : ℝ ↦ (∑ n ∈ Iic ⌊x⌋₊, if P n then Λ n else 0) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, if P p then log p else 0) =o[atTop] (fun x ↦ x * c) := by
    simpa only [id_eq, mul_comm c] using he'.const_mul_right hc
  exact (hψ.sub_isLittleO he'').congr_left (Eventually.of_forall fun x ↦ sub_sub_cancel _ _)

namespace ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- The Dirichlet L-function for a reduced residue class has a simple pole
with residue the reciprocal of the size of the unit group. -/
theorem tendsto_residueClass (ha : IsUnit a) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, residueClass a i) / n) atTop
      (nhds (q.totient : ℝ)⁻¹) := by
  refine LSeries.wienerIkehara (residueClass_nonneg a) ?_
    (continuousOn_LFunctionResidueClassAux a) ?_
  · intro σ hσ
    exact LSeriesSummable_of_abscissaOfAbsConv_lt_re <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt
        (by simp only [Complex.ofReal_re]; exact_mod_cast hσ)
  · simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using eqOn_LFunctionResidueClassAux ha

end ArithmeticFunction.vonMangoldt

/-- Higher prime powers contribute at most ψ − θ in every residue class. -/
theorem Chebyshev.theta_residueClass_isEquivalent {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, log p) ~[atTop]
      fun x ↦ x * (q.totient : ℝ)⁻¹ := by
  have ht : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  simp only [sum_filter]
  refine sum_primes_isEquivalent_of_vonMangoldt _ ?_ (by positivity)
  simpa only [vonMangoldt.residueClass, Set.indicator, Set.mem_ofPred_eq] using!
    vonMangoldt.tendsto_residueClass ha

/-- Prime counting in any reduced residue class, including the ordinary
prime number theorem at modulus one. -/
theorem Chebyshev.primeCounting_residueClass_isEquivalent {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    (fun x : ℝ ↦ (((Nat.primesLE ⌊x⌋₊).filter fun p ↦ ((p : ℕ) : ZMod q) = a).card : ℝ)) ~[atTop]
      fun x ↦ x / q.totient / log x := by
  have ht : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  simpa only [← div_eq_mul_inv] using
    primeCounting_isEquivalent_of_theta (fun p ↦ ((p : ℕ) : ZMod q) = a) (by positivity)
      (theta_residueClass_isEquivalent ha)
