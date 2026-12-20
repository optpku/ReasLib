/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Ring

/-!
# Sign-preserving polynomial pseudo-division

The cancellation steps multiply the dividend by the square of a chosen divisor
coefficient and subtract a multiple of the divisor to eliminate a prescribed
term. They use only ring operations and commute with coefficient specialization.

Given a bound on the specialized dividend degree and a fixed positive specialized
divisor degree, iteration produces a single remainder over the coefficient ring.
Under every real specialization satisfying those degree conditions, the remainder
has smaller degree than the divisor and preserves the dividend's sign at each
root of the divisor.
-/

@[expose]
public section

universe u

namespace Polynomial

variable {R : Type u} [CommRing R]

/-- Cancel the coefficient at a prescribed
degree using the square of the divisor's coefficient at degree `d` as multiplier. -/
noncomputable def squareScaledCancellation (p q : R[X]) (k d : ℕ) : R[X] :=
  C (q.coeff d ^ 2) * p - C (q.coeff d * p.coeff k) * (q * X ^ (k - d))

/-- Cancellation lowers the specialized degree
bound even when the coefficient of the term being canceled is already zero. -/
lemma natDegree_squareScaledCancellation_lt (φ : R →+* ℝ) {p q : R[X]} {k d : ℕ}
    (hd : 0 < d) (hdk : d ≤ k) (hp : (p.map φ).natDegree ≤ k) (hq : (q.map φ).natDegree = d) :
    ((squareScaledCancellation p q k d).map φ).natDegree < k := by
  -- Move specialization across the ring operations before measuring degrees.
  have hmap : (squareScaledCancellation p q k d).map φ =
      squareScaledCancellation (p.map φ) (q.map φ) k d := by
    simp only [squareScaledCancellation, Polynomial.map_sub, Polynomial.map_mul, map_C,
      Polynomial.map_pow, map_X, coeff_map, map_pow, map_mul]
  rw [hmap]
  let P := p.map φ
  let Q := q.map φ
  have hk : 0 < k := hd.trans_le hdk
  have hqd : Q.natDegree = d := hq
  have hQ : Q ≠ 0 := fun hzero ↦ hd.ne' (hqd.symm.trans (congrArg natDegree hzero))
  have hshift : (Q * X ^ (k - d)).natDegree = k := by
    rw [natDegree_mul_X_pow _ hQ, hqd, Nat.add_sub_of_le hdk]
  have hshiftCoeff : (Q * X ^ (k - d)).coeff k = Q.coeff d := calc
    _ = (Q * X ^ (k - d)).coeff (d + (k - d)) :=
      congrArg _ (Nat.add_sub_of_le hdk).symm
    _ = _ := coeff_mul_X_pow ..
  have hdeg : (squareScaledCancellation P Q k d).natDegree ≤ k := by
    -- Both terms have degree at most k before cancellation.
    unfold squareScaledCancellation
    simpa only [max_self] using natDegree_sub_le_of_le
      ((natDegree_C_mul_le _ _).trans hp) ((natDegree_C_mul_le _ _).trans_eq hshift)
  refine lt_of_le_of_ne hdeg fun heq ↦ ?_
  have hcoeff : (squareScaledCancellation P Q k d).coeff k = 0 := by
    rw [squareScaledCancellation, coeff_sub, coeff_C_mul, coeff_C_mul, hshiftCoeff]
    ring
  have hN : (squareScaledCancellation P Q k d).natDegree = k := heq
  have hleading : (squareScaledCancellation P Q k d).leadingCoeff = 0 := by
    rw [leadingCoeff, hN]
    exact hcoeff
  have hzero := leadingCoeff_eq_zero.mp hleading
  exact hk.ne' (hN.symm.trans (congrArg natDegree hzero))

/-- At a root of the specialized divisor,
square-scaled cancellation multiplies the dividend evaluation by the square of the
specialized divisor coefficient at degree `d`. -/
lemma eval_squareScaledCancellation_of_isRoot (φ : R →+* ℝ)
    {p q : R[X]} {k d : ℕ} {z : ℝ} (hz : IsRoot (q.map φ) z) :
    ((squareScaledCancellation p q k d).map φ).eval z =
      (φ (q.coeff d)) ^ 2 * (p.map φ).eval z := by
  -- The shifted divisor term vanishes at its root.
  have hroot : (q.map φ).eval z = 0 := hz
  simp only [squareScaledCancellation, Polynomial.map_sub, Polynomial.map_mul, map_C,
    Polynomial.map_pow, map_X, map_pow, eval_sub, eval_mul, eval_pow, eval_C, hroot, zero_mul,
    mul_zero, sub_zero]

/-- A uniform bound on the specialized dividend
degree and a fixed positive specialized divisor degree admit a division-free remainder.
For every specialization satisfying those bounds it has smaller degree than the divisor,
and at each divisor root its value is the original value times a positive scalar. -/
lemma existsPositiveScaledRemainder (p q : R[X]) (k d : ℕ) (hd : 0 < d) :
    ∃ r : R[X], ∀ φ : R →+* ℝ, (p.map φ).natDegree ≤ k → (q.map φ).natDegree = d →
      (r.map φ).natDegree < d ∧ ∀ z : ℝ, IsRoot (q.map φ) z →
        ∃ c : ℝ, 0 < c ∧ (r.map φ).eval z = c * (p.map φ).eval z := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases hk : k < d
    · -- A dividend already below the divisor degree is the remainder itself.
      refine ⟨p, fun φ hp _ ↦ ⟨hp.trans_lt hk, ?_⟩⟩
      exact fun z _ ↦ ⟨1, zero_lt_one, (one_mul ((p.map φ).eval z)).symm⟩
    · -- Perform the predetermined cancellation, then recurse on the smaller bound.
      have hdk := le_of_not_gt hk
      have hkpos := hd.trans_le hdk
      obtain ⟨r, hr⟩ := ih (k - 1) (Nat.sub_lt hkpos Nat.one_pos)
        (squareScaledCancellation p q k d)
      refine ⟨r, fun φ hp hq ↦ ?_⟩
      have hstep := natDegree_squareScaledCancellation_lt φ hd hdk hp hq
      obtain ⟨hdeg, hscale⟩ := hr φ (Nat.le_sub_one_of_lt hstep) hq
      refine ⟨hdeg, fun z hz ↦ ?_⟩
      obtain ⟨c, hc, heval⟩ := hscale z hz
      have hcoef : φ (q.coeff d) ≠ 0 := by
        rw [← coeff_map, ← hq, ← leadingCoeff, leadingCoeff_ne_zero]
        exact fun hzero ↦ hd.ne' (hq.symm.trans (hzero ▸ natDegree_zero))
      refine ⟨c * φ (q.coeff d) ^ 2, mul_pos hc (sq_pos_of_ne_zero hcoef), ?_⟩
      rw [heval, eval_squareScaledCancellation_of_isRoot φ hz, mul_assoc]

open SignType

/-- Cancel the coefficient at `n` using the coefficient at `d`
of the divisor, with positive scaling after real specialization. -/
noncomputable def positivePseudoRemainderStep {R : Type*} [CommRing R]
    (dividend divisor : Polynomial R) (n d : ℕ) : Polynomial R :=
  .C (divisor.coeff d ^ 2) * dividend -
    .C (divisor.coeff d * dividend.coeff n) * (Polynomial.X ^ (n - d) * divisor)

/-- Positive pseudo-division steps commute with coefficient maps. -/
lemma map_positivePseudoRemainderStep {R S : Type*} [CommRing R] [CommRing S]
    (dividend divisor : Polynomial R) (n d : ℕ) (f : R →+* S) :
    (dividend.positivePseudoRemainderStep divisor n d).map f =
      (dividend.map f).positivePseudoRemainderStep (divisor.map f) n d := by
  -- The step uses only coefficients and ring operations, with no division.
  simp [Polynomial.positivePseudoRemainderStep, Polynomial.coeff_map]

/-- A positive pseudo-division step decreases the dividend's
degree bound whenever the divisor fits inside it. -/
lemma natDegree_positivePseudoRemainderStep_le {R : Type*} [CommRing R]
    (dividend divisor : Polynomial R) (n d : ℕ) (hDividend : dividend.natDegree ≤ n + 1)
    (hDivisor : divisor.natDegree ≤ d) (hd : d ≤ n + 1) :
    (dividend.positivePseudoRemainderStep divisor (n + 1) d).natDegree ≤ n := by
  -- Both terms have degree at most `n + 1`, and their coefficients there cancel.
  let shifted := Polynomial.X ^ (n + 1 - d) * divisor
  have hs : shifted.natDegree ≤ n + 1 := by
    have hShift := Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow_le (R := R)
      (n + 1 - d)) hDivisor
    refine hShift.trans ?_
    omega
  have hStep : (dividend.positivePseudoRemainderStep divisor (n + 1) d).natDegree ≤ n + 1 := by
    simpa only [Polynomial.positivePseudoRemainderStep, max_self] using
      Polynomial.natDegree_sub_le_of_le
        ((Polynomial.natDegree_C_mul_le (divisor.coeff d ^ 2) dividend).trans hDividend)
        ((Polynomial.natDegree_C_mul_le
          (divisor.coeff d * dividend.coeff (n + 1)) shifted).trans hs)
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  by_cases he : k = n + 1
  · subst k
    have hd' : n + 1 - d ≤ n + 1 := Nat.sub_le _ _
    have he : n + 1 - (n + 1 - d) = d := by omega
    rw [Polynomial.positivePseudoRemainderStep, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      ite_eq_left hd', he]
    ring
  · have hAbove : n + 1 < k := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hStep.trans_lt hAbove)

/-- At a divisor root a positive pseudo-division step preserves
the dividend's sign when the divisor coefficient used for scaling is nonzero. -/
lemma sign_eval_positivePseudoRemainderStep (dividend divisor : Polynomial ℝ)
    (n d : ℕ) (x : ℝ) (hx : divisor.eval x = 0) (hd : divisor.coeff d ≠ 0) :
    sign ((dividend.positivePseudoRemainderStep divisor n d).eval x) = sign (dividend.eval x) := by
  -- The correction vanishes at the root; the remaining scaling is a nonzero square.
  simp only [Polynomial.positivePseudoRemainderStep, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, hx, mul_zero, sub_zero, sign_mul, sign_pos (sq_pos_of_ne_zero hd), one_mul]

/-- Uniform pseudo-division produces a polynomial whose real
specializations have smaller degree than the divisor and preserve signs at its roots. -/
lemma exists_signPreservingRemainder {R : Type*} [CommRing R]
    (divisor : Polynomial R) (d : ℕ) (hd : 0 < d) (dividend : Polynomial R) (n : ℕ) :
    ∃ remainder : Polynomial R, ∀ f : R →+* ℝ,
      (divisor.map f).natDegree = d → (dividend.map f).natDegree ≤ n →
      (remainder.map f).natDegree < d ∧ ∀ x : ℝ, (divisor.map f).eval x = 0 →
        sign ((remainder.map f).eval x) = sign ((dividend.map f).eval x) := by
  obtain ⟨r, hr⟩ := dividend.existsPositiveScaledRemainder divisor n d hd
  refine ⟨r, fun f hDivisor hDividend ↦ ?_⟩
  obtain ⟨hDegree, hScale⟩ := hr f hDividend hDivisor
  refine ⟨hDegree, fun x hx ↦ ?_⟩
  obtain ⟨c, hc, hEval⟩ := hScale x hx
  rw [hEval, sign_mul, sign_pos hc, one_mul]

end Polynomial
