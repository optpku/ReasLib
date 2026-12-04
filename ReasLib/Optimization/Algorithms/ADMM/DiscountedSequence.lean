module

public import ReasLib.Data.Int.ZeroExtension
public import ReasLib.Optimization.Algorithms.ADMM.DiscountedPairing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
import ReasLib.Analysis.Series.ZeroExtension
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discounted bilateral sequences for ADMM

A real coordinate sequence is multiplied by `α ^ k` at time `k`, cast to
the complex numbers and extended by zero at negative indices. Summability of
the weighted squared coordinate norms gives a bilateral complex `ℓ²` sequence
for Fourier analysis.

The embedding respects addition, subtraction and real scalar multiplication.
Its squared norm is the sum of the weighted squares of that coordinate, and
summing over coordinates recovers the total weighted energy.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

@[expose] public section

open scoped ENNReal BigOperators
open ADMM.ConvergenceProof (coordinateSquare)

namespace ADMM.UnitCircle.Supply

/-- Discount and complexify one real coordinate before bilateral extension. -/
noncomputable def complexSequence {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (a : Fin m) : ℤ → ℂ :=
  extendZero (fun k ↦ ((α ^ k * x k a : ℝ) : ℂ))

/-- At a natural index, the complex sequence is the cast of the discounted real coordinate. -/
@[simp] theorem complexSequence_nat {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (a : Fin m) (k : ℕ) : complexSequence α x a k = ((α ^ k * x k a : ℝ) : ℂ) :=
  extendZero_nat _ _

/-- Evaluating the discounted zero-extended complex coordinate at a natural index
minus a natural lag gives the discounted coordinate at the shifted index when
the lag is at most the index, and zero otherwise. -/
lemma complexSequence_delay_nat {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (a : Fin m) (j k : ℕ) :
    complexSequence α x a ((k : ℤ) - j) =
      if j ≤ k then ((α ^ (k - j) * x (k - j) a : ℝ) : ℂ) else 0 := by
  exact extendZero_delay _ j k

/-- The discounted complex sequence vanishes at every negative successor index. -/
@[simp] theorem complexSequence_negSucc {m : ℕ} (α : ℝ)
    (x : ℕ → Fin m → ℝ) (a : Fin m) (k : ℕ) :
    complexSequence α x a (-(k + 1 : ℤ)) = 0 := extendZero_negSucc _ _

/-- The genuine bilateral sequence belongs to Hilbert sequence space. -/
theorem complexSequence_memℓp {m : ℕ} {α : ℝ} {x : ℕ → Fin m → ℝ}
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k))) (a : Fin m) :
    Memℓp (complexSequence α x a) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
  norm_num only [ENNReal.toReal_ofNat]
  simp only [Real.rpow_two]
  apply Summable.of_nat_of_neg_add_one
  · apply (summable_weighted_coordinate hx a).congr
    intro k
    simp only [complexSequence_nat, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, timeWeight]
    simp only [← pow_mul, Nat.mul_comm]
  · simp only [complexSequence_negSucc, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact summable_zero

/-- The scalar sequence used in the bilateral Fourier transform. -/
noncomputable def complexLp {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (a : Fin m) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨complexSequence α x a, complexSequence_memℓp hx a⟩

/-- Evaluating the bundled ℓ² sequence gives the pointwise discounted complex sequence. -/
@[simp] theorem complexLp_apply {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (a : Fin m) (k : ℤ) : complexLp α x hx a k = complexSequence α x a k := rfl

end ADMM.UnitCircle.Supply

namespace ADMM.UnitCircle.Initialized

open Supply

/-- The discounted bilateral embedding of a coordinate preserves pointwise addition. -/
theorem complexLp_add {m : ℕ} (α : ℝ) (x y : ℕ → Fin m → ℝ)
    (hx : SquareSummable α x) (hy : SquareSummable α y) (a : Fin m) :
    complexLp α (x + y) (hx.add hy) a = complexLp α x hx a + complexLp α y hy a := by
  apply lp.ext
  funext k
  simp only [lp.coeFn_add, Pi.add_apply, complexLp_apply]
  change complexSequence α (x + y) a k = complexSequence α x a k + complexSequence α y a k
  cases k with
  | ofNat k =>
    change complexSequence α (x + y) a (k : ℤ) =
      complexSequence α x a (k : ℤ) + complexSequence α y a (k : ℤ)
    simp only [complexSequence_nat, Pi.add_apply, mul_add, Complex.ofReal_add]
  | negSucc k =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    simp only [complexSequence, extendZero, ite_eq_right hneg, add_zero]

/-- The discounted bilateral embedding of a coordinate preserves pointwise subtraction. -/
theorem complexLp_sub {m : ℕ} (α : ℝ) (x y : ℕ → Fin m → ℝ)
    (hx : SquareSummable α x) (hy : SquareSummable α y) (a : Fin m) :
    complexLp α (x - y) (hx.sub hy) a = complexLp α x hx a - complexLp α y hy a := by
  apply lp.ext
  funext k
  simp only [lp.coeFn_sub, Pi.sub_apply, complexLp_apply]
  change complexSequence α (x - y) a k = complexSequence α x a k - complexSequence α y a k
  cases k with
  | ofNat k =>
    change complexSequence α (x - y) a (k : ℤ) =
      complexSequence α x a (k : ℤ) - complexSequence α y a (k : ℤ)
    simp only [complexSequence_nat, Pi.sub_apply, mul_sub, Complex.ofReal_sub]
  | negSucc k =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    simp only [complexSequence, extendZero, ite_eq_right hneg, sub_zero]

/-- Real scaling of a signal becomes complex scaling by the same scalar in the discounted coordinate embedding. -/
theorem complexLp_smul {m : ℕ} (α c : ℝ) (x : ℕ → Fin m → ℝ)
    (hx : SquareSummable α x) (a : Fin m) :
    complexLp α (c • x) (hx.smul c) a = (c : ℂ) • complexLp α x hx a := by
  apply lp.ext
  funext k
  simp only [lp.coeFn_smul, Pi.smul_apply, complexLp_apply]
  change complexSequence α (c • x) a k = (c : ℂ) * complexSequence α x a k
  cases k with
  | ofNat k =>
    change complexSequence α (c • x) a (k : ℤ) = (c : ℂ) * complexSequence α x a (k : ℤ)
    simp only [complexSequence_nat, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  | negSucc k =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    simp only [complexSequence, extendZero, ite_eq_right hneg, mul_zero]

/-- The discounted bilateral embedding of a coordinate preserves pointwise negation. -/
theorem complexLp_neg {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (hx : SquareSummable α x) (a : Fin m) :
    complexLp α (-x) hx.neg a = -complexLp α x hx a := by
  have h := complexLp_smul α (-1) x hx a
  simpa only [neg_one_smul, Complex.ofReal_neg, Complex.ofReal_one] using h

/-- The squared norm of a discounted bilateral complex coordinate equals its weighted real energy. -/
theorem complexLp_norm_sq {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (hx : SquareSummable α x) (a : Fin m) :
    ‖complexLp α x hx a‖ ^ 2 = ∑' k, timeWeight α k * (x k a) ^ 2 := by
  have hnorm : ‖complexLp α x hx a‖ ^ 2 = ∑' k : ℤ, ‖complexLp α x hx a k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) (complexLp α x hx a)
  rw [hnorm]
  have heq : (fun k : ℤ ↦ ‖complexLp α x hx a k‖ ^ 2) =
      extendZero (fun k ↦ timeWeight α k * (x k a) ^ 2) := by
    funext k
    cases k with
    | ofNat k =>
      change ‖complexLp α x hx a (k : ℤ)‖ ^ 2 =
        extendZero (fun j ↦ timeWeight α j * (x j a) ^ 2) (k : ℤ)
      simp only [complexLp_apply, complexSequence_nat, extendZero_nat,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, timeWeight, pow_mul]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
    | negSucc k =>
      have hneg : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
      simp only [complexLp_apply, complexSequence, extendZero, ite_eq_right hneg, norm_zero]
      norm_num
  rw [heq, tsum_extendZero (summable_weighted_coordinate hx a)]

/-- The sum of the squared norms of the discounted bilateral complex coordinates equals the weighted real vector energy. -/
theorem complexLp_coordinate_energy {m : ℕ} (α : ℝ) (x : ℕ → Fin m → ℝ)
    (hx : SquareSummable α x) :
    (∑ a : Fin m, ‖complexLp α x hx a‖ ^ 2) =
      ∑' k, timeWeight α k * coordinateSquare (x k) := by
  simp only [complexLp_norm_sq]
  rw [← Summable.tsum_finsetSum (fun a _ ↦ summable_weighted_coordinate hx a)]
  apply tsum_congr
  intro k
  simp only [coordinateSquare, dotProduct, pow_two, Finset.mul_sum]

end ADMM.UnitCircle.Initialized
