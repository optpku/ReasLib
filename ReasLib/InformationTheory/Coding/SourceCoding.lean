/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.InformationTheory.Coding.Kraft
public import ReasLib.Probability.Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy bounds for prefix source codes

For a probability distribution on a finite source alphabet and a radix
`b ≥ 2`, every `b`-ary prefix code has expected length at least the
base-`b` entropy. Conversely, there is a prefix code on the entire source
alphabet whose expected length is at most the entropy plus one.

The construction uses the Kraft inequality and Shannon lengths, with
separate treatment of symbols of probability zero. The file also
specializes both bounds to binary codes.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 5.
-/

public section

open scoped BigOperators

namespace InformationTheory.PrefixCode

variable {E : Type*}

/-- A natural radix `b ≥ 2` has real value greater than one. -/
private theorem nat_base_one_lt (b : ℕ) (hb : 2 ≤ b) : (1 : ℝ) < b := by
  have h : (1 : ℕ) < b := lt_of_lt_of_le one_lt_two hb
  exact_mod_cast h

/-- For a finite source law `p` and a radix `b ≥ 2`, the real base-`b` entropy of `p`
is at most the expected length of every prefix code over `Fin b`. -/
theorem entropyInBase_le_expectedLength [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E) (C : PrefixCode (Fin b) E) :
    (p.entropyInBase (LogBase.ofNat b hb)).toReal ≤ C.expectedLength p :=
  entropyInBase_le_expectedLength_of_kraft b hb p C (kraft_sum_le_one b hb C)

/-- A strictly positive sub-probability on a finite alphabet yields
base-`b` Shannon lengths satisfying both the Kraft inequality and the usual pointwise `+1`
ceiling bound. -/
theorem existsNatBaseLengthsOfSubprobability [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (q : E → ℝ) (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e : E, q e ≤ 1) :
    ∃ ℓ : E → ℕ,
      (∀ e, ((1 / b : ℝ) ^ ℓ e) ≤ q e) ∧
      (∀ e, (ℓ e : ℝ) ≤ -Real.logb (LogBase.ofNat b hb).val (q e) + 1) ∧
      (∑ e : E, ((1 / b : ℝ) ^ ℓ e) ≤ 1) := by
  let ℓ : E → ℕ := fun e ↦ ⌈-Real.logb (LogBase.ofNat b hb).val (q e)⌉₊
  have hpow_le : ∀ e, ((1 / b : ℝ) ^ ℓ e) ≤ q e := by
    -- The Shannon ceiling places the `b`-adic mass `b^{-ℓ(e)}` below `q(e)`.
    intro e
    have hq_le_one : q e ≤ 1 := by
      calc
        q e ≤ ∑ x : E, q x := by
          simpa using Finset.single_le_sum (fun x _ ↦ le_of_lt (hq_pos x)) (Finset.mem_univ e)
        _ ≤ 1 := hq_sum
    have hceil : -Real.logb (LogBase.ofNat b hb).val (q e) ≤ ℓ e := Nat.le_ceil _
    have hpow :
        ((LogBase.ofNat b hb).val ^ (-(ℓ e : ℝ))) ≤ q e := by
      have hle_log : (-(ℓ e : ℝ)) ≤ Real.logb (LogBase.ofNat b hb).val (q e) := by
        linarith
      exact (Real.le_logb_iff_rpow_le (nat_base_one_lt b hb) (hq_pos e)).mp hle_log
    calc
      ((1 / b : ℝ) ^ ℓ e) = ((1 / b : ℝ) ^ (ℓ e : ℝ)) := by
        rw [Real.rpow_natCast]
      _ = (((LogBase.ofNat b hb).val⁻¹) ^ (ℓ e : ℝ)) := by
        change ((1 / (b : ℝ)) ^ (ℓ e : ℝ)) = (((b : ℝ)⁻¹) ^ (ℓ e : ℝ))
        rw [one_div]
      _ = ((LogBase.ofNat b hb).val ^ (-(ℓ e : ℝ))) := by
        exact (Real.rpow_neg_eq_inv_rpow (LogBase.ofNat b hb).val (ℓ e : ℝ)).symm
      _ ≤ q e := hpow
  have hbound : ∀ e, (ℓ e : ℝ) ≤ -Real.logb (LogBase.ofNat b hb).val (q e) + 1 := by
    -- The natural ceiling is always less than one above the real number it rounds.
    intro e
    have hnonneg : 0 ≤ -Real.logb (LogBase.ofNat b hb).val (q e) := by
      have hq_le_one : q e ≤ 1 := by
        calc
          q e ≤ ∑ x : E, q x := by
            simpa using Finset.single_le_sum (fun x _ ↦ le_of_lt (hq_pos x)) (Finset.mem_univ e)
          _ ≤ 1 := hq_sum
      have hlog_nonpos : Real.logb (LogBase.ofNat b hb).val (q e) ≤ 0 := by
        exact (Real.logb_le_iff_le_rpow (nat_base_one_lt b hb) (hq_pos e)).2 (by simpa)
      linarith
    exact (Nat.ceil_lt_add_one hnonneg).le
  have hkraft : ∑ e : E, ((1 / b : ℝ) ^ ℓ e) ≤ 1 := by
    -- Summing the pointwise `b`-adic bounds yields the Kraft inequality.
    refine le_trans ?_ hq_sum
    exact Finset.sum_le_sum fun e _ ↦ hpow_le e
  exact ⟨ℓ, hpow_le, hbound, hkraft⟩

/-- Any finite family can be assigned a uniform base-`b` tail depth
whose Kraft sum still fits inside a single `b`-ary subtree. -/
theorem existsNatBaseTailLengths (b : ℕ) (hb : 2 ≤ b) {Z : Type*} [Fintype Z] :
    ∃ τ : Z → ℕ, ∑ z : Z, ((1 / b : ℝ) ^ τ z) ≤ 1 := by
  classical
  let n : ℕ := Fintype.card Z
  let τ : Z → ℕ := fun _ ↦ n
  have hcard_le_pow : n ≤ b ^ n := by
    exact le_trans n.lt_two_pow_self.le (Nat.pow_le_pow_left hb _)
  have hreal : (n : ℝ) * ((1 / b : ℝ) ^ n) ≤ 1 := by
    have hpow_pos : 0 < (b : ℝ) ^ n := by positivity
    have hcard_le_pow_real : (n : ℝ) ≤ (b : ℝ) ^ n := by
      exact_mod_cast hcard_le_pow
    have hdiv : (n : ℝ) / (b : ℝ) ^ n ≤ 1 := by
      refine (div_le_iff₀ hpow_pos).2 ?_
      simpa using hcard_le_pow_real
    simpa [one_div, inv_pow, div_eq_mul_inv, τ, n] using hdiv
  refine ⟨τ, ?_⟩
  -- All zero-mass symbols receive the same deep tail, so the Kraft sum is just a constant count.
  calc
    ∑ z : Z, ((1 / b : ℝ) ^ τ z) = (Fintype.card Z : ℝ) * ((1 / b : ℝ) ^ n) := by
      simp [τ, n]
    _ ≤ 1 := hreal

/-- The base-`b` Shannon length is zero at zero mass and otherwise the natural ceiling of
the negated logarithm of the source mass. -/
@[expose] noncomputable def shannonLengthInNatBase
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E) (e : E) : ℕ :=
  if p e = 0 then 0 else ⌈-Real.logb (LogBase.ofNat b hb).val (p e).toReal⌉₊

/-- The Shannon length is the ceiling of the ideal length on the support and zero elsewhere. -/
theorem shannonLengthInNatBase_def (b : ℕ) (hb : 2 ≤ b) (p : PMF E) (e : E) :
    shannonLengthInNatBase b hb p e =
      if p e = 0 then 0 else ⌈-Real.logb (LogBase.ofNat b hb).val (p e).toReal⌉₊ := rfl

/-- On the support of `p`, the base-`b` Shannon ceiling length
satisfies the usual pointwise `+1` bound. -/
private theorem shannonLengthInNatBase_le_entropy_term [Finite E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E) (e : E) (hp : p e ≠ 0) :
    (shannonLengthInNatBase b hb p e : ℝ) ≤
      -Real.logb (LogBase.ofNat b hb).val (p e).toReal + 1 := by
  -- The Shannon ceiling differs from the ideal base-`b` length by at most one digit.
  have hq_pos : 0 < (p e).toReal := ENNReal.toReal_pos hp (p.apply_ne_top e)
  have hq_le_one : (p e).toReal ≤ 1 := by
    simpa using (ENNReal.toReal_le_toReal (p.apply_ne_top e) ENNReal.one_ne_top).2
      (p.coe_le_one e)
  have hlog_nonpos : Real.logb (LogBase.ofNat b hb).val (p e).toReal ≤ 0 := by
    exact (Real.logb_le_iff_le_rpow (nat_base_one_lt b hb) hq_pos).2 (by simpa)
  have hnonneg : 0 ≤ -Real.logb (LogBase.ofNat b hb).val (p e).toReal := by
    linarith
  simpa [shannonLengthInNatBase, hp] using (Nat.ceil_lt_add_one hnonneg).le

/-- On the support of `p`, the base-`b` Shannon ceiling length
produces a `b`-adic mass bounded above by `p`. -/
private theorem shannonMassInNatBase_le_toReal [Finite E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E) (e : E) (hp : p e ≠ 0) :
    ((1 / b : ℝ) ^ shannonLengthInNatBase b hb p e) ≤ (p e).toReal := by
  -- Exponentiating the ceiling inequality gives the standard Shannon upper bound.
  have hq_pos : 0 < (p e).toReal := ENNReal.toReal_pos hp (p.apply_ne_top e)
  have hceil : -Real.logb (LogBase.ofNat b hb).val (p e).toReal ≤ shannonLengthInNatBase b hb p e := by
    simpa [shannonLengthInNatBase, hp] using
      (Nat.le_ceil (-Real.logb (LogBase.ofNat b hb).val (p e).toReal))
  have hpow :
      ((LogBase.ofNat b hb).val ^ (-(shannonLengthInNatBase b hb p e : ℝ))) ≤ (p e).toReal := by
    have hle_log : (-(shannonLengthInNatBase b hb p e : ℝ)) ≤
        Real.logb (LogBase.ofNat b hb).val (p e).toReal := by
      linarith
    exact (Real.le_logb_iff_rpow_le (nat_base_one_lt b hb) hq_pos).mp hle_log
  calc
    ((1 / b : ℝ) ^ shannonLengthInNatBase b hb p e) =
        ((1 / b : ℝ) ^ (shannonLengthInNatBase b hb p e : ℝ)) := by
      rw [Real.rpow_natCast]
    _ = (((LogBase.ofNat b hb).val⁻¹) ^ (shannonLengthInNatBase b hb p e : ℝ)) := by
      change ((1 / (b : ℝ)) ^ (shannonLengthInNatBase b hb p e : ℝ)) =
        (((b : ℝ)⁻¹) ^ (shannonLengthInNatBase b hb p e : ℝ))
      rw [one_div]
    _ = ((LogBase.ofNat b hb).val ^ (-(shannonLengthInNatBase b hb p e : ℝ))) := by
      exact
        (Real.rpow_neg_eq_inv_rpow (LogBase.ofNat b hb).val
          (shannonLengthInNatBase b hb p e : ℝ)).symm
    _ ≤ (p e).toReal := hpow

/-- The real masses of `p` still sum to `1` after restricting to the
positive support. -/
private theorem sumToRealPmfOnSupport [Fintype E] (p : PMF E) :
    (∑ e ∈ Finset.univ.filter (fun e ↦ p e ≠ 0), (p e).toReal) = 1 := by
  -- The zero-mass symbols contribute nothing, so the support carries the full mass.
  have hsplit :
      (∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), (p e).toReal) +
          ∑ e ∈ Finset.univ.filter (fun e ↦ p e ≠ 0), (p e).toReal = 1 := by
    calc
      (∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), (p e).toReal) +
            ∑ e ∈ Finset.univ.filter (fun e ↦ p e ≠ 0), (p e).toReal =
          ∑ e : E, (p e).toReal := by
        simpa using
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0)
            (fun e ↦ (p e).toReal))
      _ = 1 := PMF.sum_toReal_eq_one p
  have hzero :
      ∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), (p e).toReal = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have hp : p e = 0 := by simpa using he
    simp [hp]
  linarith

/-- If the support Shannon `b`-adic masses already saturate the full
tree, then they agree termwise with the source masses. -/
theorem supportShannonLengthsInNatBase_eq_p_of_kraft_eq_one [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E)
    (hKraft :
      (∑ e ∈ Finset.univ.filter (fun e ↦ p e ≠ 0),
        ((1 / b : ℝ) ^ shannonLengthInNatBase b hb p e)) = 1) :
    ∀ e, p e ≠ 0 → ((1 / b : ℝ) ^ shannonLengthInNatBase b hb p e) = (p e).toReal := by
  -- Equality of the total sums forces equality of each nonnegative support deficit.
  intro e hp
  let NZ : Finset E := Finset.univ.filter fun x ↦ p x ≠ 0
  let d : E → ℝ := fun x ↦ (p x).toReal - ((1 / b : ℝ) ^ shannonLengthInNatBase b hb p x)
  have hd_nonneg : ∀ x ∈ NZ, 0 ≤ d x := by
    intro x hx
    have hx' : p x ≠ 0 := by simpa [NZ] using hx
    exact sub_nonneg.mpr (shannonMassInNatBase_le_toReal b hb p x hx')
  have hsum_d : ∑ x ∈ NZ, d x = 0 := by
    calc
      ∑ x ∈ NZ, d x =
          (∑ x ∈ NZ, (p x).toReal) -
            ∑ x ∈ NZ, ((1 / b : ℝ) ^ shannonLengthInNatBase b hb p x) := by
        simp [NZ, d, Finset.sum_sub_distrib]
      _ = 1 - 1 := by rw [sumToRealPmfOnSupport p, hKraft]
      _ = 0 := by ring
  have heq_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x hx ↦ hd_nonneg x hx)).1 hsum_d e (by
      simpa [NZ] using hp)
  dsimp [d] at heq_zero
  linarith

/-- Removing the zero-mass symbols does not change the finite
base-`b` entropy sum. -/
private theorem entropyInNatBase_toReal_eq_support_sum [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E) :
    (p.entropyInBase (LogBase.ofNat b hb)).toReal =
      -∑ e ∈ Finset.univ.filter (fun e ↦ p e ≠ 0),
        (p e).toReal * Real.logb (LogBase.ofNat b hb).val (p e).toReal := by
  let Z : Finset E := Finset.univ.filter fun e ↦ p e = 0
  let NZ : Finset E := Finset.univ.filter fun e ↦ p e ≠ 0
  let f : E → ℝ := fun e ↦ (p e).toReal * Real.logb (LogBase.ofNat b hb).val (p e).toReal
  have hzero : ∑ e ∈ Z, f e = 0 := by
    -- Zero-mass terms vanish because the multiplicative factor `(p e).toReal` is already zero.
    apply Finset.sum_eq_zero
    intro e he
    have hp : p e = 0 := by simpa [Z] using he
    simp [f, hp]
  have hsplit : ∑ e : E, f e = (∑ e ∈ Z, f e) + ∑ e ∈ NZ, f e := by
    -- Split the full finite entropy sum into the zero-mass and positive-support parts.
    symm
    simpa [Z, NZ, f] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0) f)
  have hsupport : ∑ e : E, f e = ∑ e ∈ NZ, f e := by
    rw [hsplit, hzero, zero_add]
  -- Replace the full entropy sum by the support-restricted one.
  rw [PMF.entropyInBase_toReal_eq_sum, hsupport]

/-- The Shannon support lengths already satisfy the standard
`H_b + 1` expected-length bound. -/
private theorem shannonSupportExpectedLengthInNatBase_le_entropy_add_one [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E) :
    (∑ e ∈ Finset.univ.filter (fun e ↦ p e ≠ 0),
      (p e).toReal * (shannonLengthInNatBase b hb p e : ℝ)) ≤
        (p.entropyInBase (LogBase.ofNat b hb)).toReal + 1 := by
  let NZ : Finset E := Finset.univ.filter fun e ↦ p e ≠ 0
  -- Apply the pointwise Shannon ceiling estimate on the positive support and sum the result.
  calc
    ∑ e ∈ NZ, (p e).toReal * (shannonLengthInNatBase b hb p e : ℝ) ≤
        ∑ e ∈ NZ,
          (-((p e).toReal * Real.logb (LogBase.ofNat b hb).val (p e).toReal) + (p e).toReal) := by
      refine Finset.sum_le_sum ?_
      intro e he
      have hp : p e ≠ 0 := by simpa [NZ] using he
      have hmul :
          (p e).toReal * (shannonLengthInNatBase b hb p e : ℝ) ≤
            (p e).toReal * (-Real.logb (LogBase.ofNat b hb).val (p e).toReal + 1) := by
        exact mul_le_mul_of_nonneg_left
          (shannonLengthInNatBase_le_entropy_term b hb p e hp) ENNReal.toReal_nonneg
      nlinarith
    _ = (-∑ e ∈ NZ, (p e).toReal * Real.logb (LogBase.ofNat b hb).val (p e).toReal) +
          ∑ e ∈ NZ, (p e).toReal := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_neg_distrib]
    _ = (p.entropyInBase (LogBase.ofNat b hb)).toReal + 1 := by
      rw [entropyInNatBase_toReal_eq_support_sum b hb p, sumToRealPmfOnSupport p]

/-- When the support Shannon Kraft sum saturates the full `b`-ary
tree, the support Shannon expected length is exactly `H_b(p)`. -/
private theorem shannonSupportExpectedLengthInNatBase_eq_entropy_of_kraft_eq_one [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E)
    (hKraft :
      (∑ e ∈ Finset.univ.filter (fun e ↦ p e ≠ 0),
        ((1 / b : ℝ) ^ shannonLengthInNatBase b hb p e)) = 1) :
    (∑ e ∈ Finset.univ.filter (fun e ↦ p e ≠ 0),
      (p e).toReal * (shannonLengthInNatBase b hb p e : ℝ)) =
        (p.entropyInBase (LogBase.ofNat b hb)).toReal := by
  let NZ : Finset E := Finset.univ.filter fun e ↦ p e ≠ 0
  have hmass := supportShannonLengthsInNatBase_eq_p_of_kraft_eq_one b hb p hKraft
  -- Rewrite each support term using the exact `b`-adic identity
  -- supplied by the saturated Kraft sum.
  calc
    ∑ e ∈ NZ, (p e).toReal * (shannonLengthInNatBase b hb p e : ℝ) =
        ∑ e ∈ NZ, -((p e).toReal * Real.logb (LogBase.ofNat b hb).val (p e).toReal) := by
      refine Finset.sum_congr rfl ?_
      intro e he
      have hp : p e ≠ 0 := by simpa [NZ] using he
      have hlog :
          Real.logb (LogBase.ofNat b hb).val (p e).toReal =
            -(shannonLengthInNatBase b hb p e : ℝ) := by
        have hself : Real.logb (LogBase.ofNat b hb).val (b : ℝ) = 1 := by
          exact Real.logb_self_eq_one (nat_base_one_lt b hb)
        rw [← hmass e hp, Real.logb_pow, one_div, Real.logb_inv, hself]
        ring
      rw [hlog]
      ring
    _ = (p.entropyInBase (LogBase.ofNat b hb)).toReal := by
      calc
        ∑ e ∈ NZ, -((p e).toReal * Real.logb (LogBase.ofNat b hb).val (p e).toReal) =
            -∑ e ∈ NZ, (p e).toReal * Real.logb (LogBase.ofNat b hb).val (p e).toReal := by
          rw [← Finset.sum_neg_distrib]
        _ = (p.entropyInBase (LogBase.ofNat b hb)).toReal := by
          exact (entropyInNatBase_toReal_eq_support_sum b hb p).symm

/-- There is a full base-`b` length family whose Kraft sum is at most
`1` and whose `p`-expected length is at most `H_b(p) + 1`. -/
theorem exists_lengths_le_entropyInBase_add_one [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E) :
    ∃ ℓ : E → ℕ,
      (∑ e : E, ((1 / b : ℝ) ^ ℓ e) ≤ 1) ∧
      (∑ e : E, (p e).toReal * (ℓ e : ℝ) ≤ (p.entropyInBase (LogBase.ofNat b hb)).toReal + 1) := by
  classical
  let NZ : Finset E := Finset.univ.filter fun e ↦ p e ≠ 0
  let Z0 := {e : E // p e = 0}
  let m : E → ℕ := shannonLengthInNatBase b hb p
  let K : ℝ := ∑ e ∈ NZ, ((1 / b : ℝ) ^ m e)
  have hK_le : K ≤ 1 := by
    -- The Shannon support masses are pointwise bounded by `p`, so their sum is at most `1`.
    calc
      K = ∑ e ∈ NZ, ((1 / b : ℝ) ^ m e) := rfl
      _ ≤ ∑ e ∈ NZ, (p e).toReal := by
        refine Finset.sum_le_sum ?_
        intro e he
        have hp : p e ≠ 0 := by simpa [NZ] using he
        simpa [m] using shannonMassInNatBase_le_toReal b hb p e hp
      _ = 1 := sumToRealPmfOnSupport p
  have htail : ∃ τ : Z0 → ℕ, ∑ z : Z0, ((1 / b : ℝ) ^ τ z) ≤ 1 :=
    existsNatBaseTailLengths b hb
  rcases htail with ⟨τ, hτ⟩
  rcases lt_or_eq_of_le hK_le with hKlt | hKeq
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ((1 / b : ℝ) ^ k) < 1 - K := by
      -- Strict slack in the support Kraft sum leaves room for a deep zero-mass tail.
      exact exists_pow_lt_of_lt_one (sub_pos.mpr hKlt) (by
        simpa [one_div] using inv_lt_one_of_one_lt₀ (nat_base_one_lt b hb))
    let ℓ : E → ℕ := fun e ↦
      if hp : p e = 0 then k + τ ⟨e, hp⟩ else m e
    refine ⟨ℓ, ?_, ?_⟩
    · have hzero_kraft :
          (∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), ((1 / b : ℝ) ^ ℓ e)) ≤
            ((1 / b : ℝ) ^ k) := by
        -- Shift the generic zero-tail family to depth `k`; its Kraft mass scales by `b^{-k}`.
        calc
          ∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), ((1 / b : ℝ) ^ ℓ e) =
              ∑ z ∈ Finset.subtype (fun e ↦ p e = 0) Finset.univ,
                ((1 / b : ℝ) ^ (k + τ z)) := by
            rw [← Finset.sum_subtype_eq_sum_filter]
            apply Finset.sum_congr rfl
            intro z hz
            simp [ℓ, z.2]
          _ = ∑ z : Z0, ((1 / b : ℝ) ^ (k + τ z)) := by
            simp [Z0]
          _ = ((1 / b : ℝ) ^ k) * ∑ z : Z0, ((1 / b : ℝ) ^ τ z) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z hz
            rw [pow_add]
          _ ≤ ((1 / b : ℝ) ^ k) * 1 := by
            gcongr
          _ = ((1 / b : ℝ) ^ k) := by ring
      have hsupport_kraft :
          ∑ e ∈ NZ, ((1 / b : ℝ) ^ ℓ e) = K := by
        -- On the positive support, the length family is exactly the Shannon family.
        apply Finset.sum_congr rfl
        intro e he
        have hp : p e ≠ 0 := by simpa [NZ] using he
        simp [ℓ, hp, m]
      -- Split the Kraft sum into zero-mass and positive-support pieces.
      calc
        ∑ e : E, ((1 / b : ℝ) ^ ℓ e) =
            (∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), ((1 / b : ℝ) ^ ℓ e)) +
              ∑ e ∈ NZ, ((1 / b : ℝ) ^ ℓ e) := by
          symm
          simpa [NZ] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0)
              (fun e ↦ ((1 / b : ℝ) ^ ℓ e)))
        _ ≤ ((1 / b : ℝ) ^ k) + K := by
          have hsupport_kraft_le : ∑ e ∈ NZ, ((1 / b : ℝ) ^ ℓ e) ≤ K := by
            rw [hsupport_kraft]
          linarith
        _ ≤ 1 := by
          linarith
    · have hzero_exp :
          ∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), (p e).toReal * (ℓ e : ℝ) = 0 := by
        -- Zero-mass symbols contribute nothing to the expected length.
        apply Finset.sum_eq_zero
        intro e he
        have hp : p e = 0 := by simpa using he
        simp [hp]
      have hsupport_exp :
          ∑ e ∈ NZ, (p e).toReal * (ℓ e : ℝ) =
            ∑ e ∈ NZ, (p e).toReal * (m e : ℝ) := by
        -- The support lengths are unchanged in the slack case.
        apply Finset.sum_congr rfl
        intro e he
        have hp : p e ≠ 0 := by simpa [NZ] using he
        simp [ℓ, hp, m]
      -- The zero part vanishes, so the expected-length bound comes entirely from the support.
      calc
        ∑ e : E, (p e).toReal * (ℓ e : ℝ) =
            (∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), (p e).toReal * (ℓ e : ℝ)) +
              ∑ e ∈ NZ, (p e).toReal * (ℓ e : ℝ) := by
          symm
          simpa [NZ] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0)
              (fun e ↦ (p e).toReal * (ℓ e : ℝ)))
        _ = ∑ e ∈ NZ, (p e).toReal * (ℓ e : ℝ) := by
          rw [hzero_exp, zero_add]
        _ = ∑ e ∈ NZ, (p e).toReal * (m e : ℝ) := hsupport_exp
        _ ≤ (p.entropyInBase (LogBase.ofNat b hb)).toReal + 1 := by
          simpa [m] using shannonSupportExpectedLengthInNatBase_le_entropy_add_one b hb p
  · obtain ⟨e₀, he₀⟩ : ∃ e₀, p e₀ ≠ 0 := p.support_nonempty
    let ℓ : E → ℕ := fun e ↦
      if hp : p e = 0 then m e₀ + 1 + τ ⟨e, hp⟩ else if e = e₀ then m e + 1 else m e
    refine ⟨ℓ, ?_, ?_⟩
    · have hzero_kraft :
          (∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), ((1 / b : ℝ) ^ ℓ e)) ≤
            ((1 / b : ℝ) ^ (m e₀ + 1)) := by
        -- The zero-mass tail sits inside the sibling subtree freed at depth `m e₀ + 1`.
        calc
          ∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), ((1 / b : ℝ) ^ ℓ e) =
              ∑ z ∈ Finset.subtype (fun e ↦ p e = 0) Finset.univ,
                ((1 / b : ℝ) ^ (m e₀ + 1 + τ z)) := by
            rw [← Finset.sum_subtype_eq_sum_filter]
            apply Finset.sum_congr rfl
            intro z hz
            simp [ℓ, z.2]
          _ = ∑ z : Z0, ((1 / b : ℝ) ^ (m e₀ + 1 + τ z)) := by
            simp [Z0]
          _ = ((1 / b : ℝ) ^ (m e₀ + 1)) * ∑ z : Z0, ((1 / b : ℝ) ^ τ z) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z hz
            rw [pow_add]
          _ ≤ ((1 / b : ℝ) ^ (m e₀ + 1)) * 1 := by
            gcongr
          _ = ((1 / b : ℝ) ^ (m e₀ + 1)) := by ring
      have he₀_mem_NZ : e₀ ∈ NZ := by simp [NZ, he₀]
      have hsupport_kraft :
          ∑ e ∈ NZ, ((1 / b : ℝ) ^ ℓ e) =
            K - ((1 / b : ℝ) ^ m e₀) + ((1 / b : ℝ) ^ (m e₀ + 1)) := by
        -- Lengthening one support atom by one digit removes all but one child subtree.
        calc
          ∑ e ∈ NZ, ((1 / b : ℝ) ^ ℓ e) =
              ((1 / b : ℝ) ^ ℓ e₀) + ∑ e ∈ NZ.erase e₀, ((1 / b : ℝ) ^ ℓ e) := by
            simpa [add_comm, add_left_comm, add_assoc] using
              (Finset.sum_erase_add NZ (fun e ↦ ((1 / b : ℝ) ^ ℓ e)) he₀_mem_NZ).symm
          _ = ((1 / b : ℝ) ^ (m e₀ + 1)) + ∑ e ∈ NZ.erase e₀, ((1 / b : ℝ) ^ m e) := by
            congr 1
            · simp [ℓ, he₀]
            · apply Finset.sum_congr rfl
              intro e he
              have hp : p e ≠ 0 := by
                simpa [NZ] using (Finset.mem_of_mem_erase he)
              have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
              simp [ℓ, hp, hne, m]
          _ = K - ((1 / b : ℝ) ^ m e₀) + ((1 / b : ℝ) ^ (m e₀ + 1)) := by
            have hKsplit :
                K = ((1 / b : ℝ) ^ m e₀) + ∑ e ∈ NZ.erase e₀, ((1 / b : ℝ) ^ m e) := by
              rw [show K = ∑ e ∈ NZ, ((1 / b : ℝ) ^ m e) by rfl]
              simpa [add_comm, add_left_comm, add_assoc] using
                (Finset.sum_erase_add NZ (fun e ↦ ((1 / b : ℝ) ^ m e)) he₀_mem_NZ).symm
            linarith
      -- The freed sibling subtree has exactly the same Kraft mass as the lengthened child cylinder.
      calc
        ∑ e : E, ((1 / b : ℝ) ^ ℓ e) =
            (∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), ((1 / b : ℝ) ^ ℓ e)) +
              ∑ e ∈ NZ, ((1 / b : ℝ) ^ ℓ e) := by
          symm
          simpa [NZ] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0)
              (fun e ↦ ((1 / b : ℝ) ^ ℓ e)))
        _ ≤ ((1 / b : ℝ) ^ (m e₀ + 1)) +
              (K - ((1 / b : ℝ) ^ m e₀) + ((1 / b : ℝ) ^ (m e₀ + 1))) := by
          have hsupport_kraft_le :
              ∑ e ∈ NZ, ((1 / b : ℝ) ^ ℓ e) ≤
                K - ((1 / b : ℝ) ^ m e₀) + ((1 / b : ℝ) ^ (m e₀ + 1)) := by
            rw [hsupport_kraft]
          linarith
        _ ≤ K := by
          have hpow_nonneg : 0 ≤ ((1 / b : ℝ) ^ m e₀) := by positivity
          have hb_two : (2 : ℝ) ≤ b := by
            exact_mod_cast hb
          have hb_inv : (1 / b : ℝ) ≤ (1 / 2 : ℝ) := by
            have hb_ne : (b : ℝ) ≠ 0 := by positivity
            norm_num
            field_simp [hb_ne]
            nlinarith
          have hpair :
              ((1 / b : ℝ) ^ m e₀) * (1 / b : ℝ) +
                  ((1 / b : ℝ) ^ m e₀) * (1 / b : ℝ) ≤
                ((1 / b : ℝ) ^ m e₀) := by
            nlinarith
          have hsucc : ((1 / b : ℝ) ^ (m e₀ + 1)) = ((1 / b : ℝ) ^ m e₀) * (1 / b : ℝ) := by
            rw [pow_succ]
          linarith
        _ ≤ 1 := by simp [hKeq]
    · have hzero_exp :
          ∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), (p e).toReal * (ℓ e : ℝ) = 0 := by
        -- The zero-mass symbols still make no contribution after being moved into the tail.
        apply Finset.sum_eq_zero
        intro e he
        have hp : p e = 0 := by simpa using he
        simp [hp]
      have he₀_mem_NZ : e₀ ∈ NZ := by simp [NZ, he₀]
      have hsupport_exp :
          ∑ e ∈ NZ, (p e).toReal * (ℓ e : ℝ) =
            (∑ e ∈ NZ, (p e).toReal * (m e : ℝ)) + (p e₀).toReal := by
        -- The only change on the support is the one extra digit assigned to `e₀`.
        calc
          ∑ e ∈ NZ, (p e).toReal * (ℓ e : ℝ) =
              (p e₀).toReal * (ℓ e₀ : ℝ) + ∑ e ∈ NZ.erase e₀, (p e).toReal * (ℓ e : ℝ) := by
            simpa [add_comm, add_left_comm, add_assoc] using
              (Finset.sum_erase_add NZ (fun e ↦ (p e).toReal * (ℓ e : ℝ)) he₀_mem_NZ).symm
          _ = (p e₀).toReal * ((m e₀ : ℝ) + 1) +
                ∑ e ∈ NZ.erase e₀, (p e).toReal * (m e : ℝ) := by
            congr 1
            · simp [ℓ, he₀]
            · apply Finset.sum_congr rfl
              intro e he
              have hp : p e ≠ 0 := by
                simpa [NZ] using (Finset.mem_of_mem_erase he)
              have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
              simp [ℓ, hp, hne, m]
          _ = ((p e₀).toReal * (m e₀ : ℝ) + (p e₀).toReal) +
                ∑ e ∈ NZ.erase e₀, (p e).toReal * (m e : ℝ) := by
            ring_nf
          _ = (∑ e ∈ NZ, (p e).toReal * (m e : ℝ)) + (p e₀).toReal := by
            have hsum :
                ∑ e ∈ NZ, (p e).toReal * (m e : ℝ) =
                  (p e₀).toReal * (m e₀ : ℝ) + ∑ e ∈ NZ.erase e₀, (p e).toReal * (m e : ℝ) := by
              simpa [add_comm, add_left_comm, add_assoc] using
                (Finset.sum_erase_add NZ (fun e ↦ (p e).toReal * (m e : ℝ)) he₀_mem_NZ).symm
            rw [hsum]
            ring
      have he₀_le_one : (p e₀).toReal ≤ 1 := by
        calc
          (p e₀).toReal ≤ ∑ e : E, (p e).toReal := by
            simpa using
              Finset.single_le_sum (fun e _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ e₀)
          _ = 1 := PMF.sum_toReal_eq_one p
      -- The saturated Shannon support already has entropy cost exactly `H_b`;
      -- only one extra digit remains.
      calc
        ∑ e : E, (p e).toReal * (ℓ e : ℝ) =
            (∑ e ∈ Finset.univ.filter (fun e ↦ p e = 0), (p e).toReal * (ℓ e : ℝ)) +
              ∑ e ∈ NZ, (p e).toReal * (ℓ e : ℝ) := by
          symm
          simpa [NZ] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0)
              (fun e ↦ (p e).toReal * (ℓ e : ℝ)))
        _ = ∑ e ∈ NZ, (p e).toReal * (ℓ e : ℝ) := by
          rw [hzero_exp, zero_add]
        _ = (∑ e ∈ NZ, (p e).toReal * (m e : ℝ)) + (p e₀).toReal := hsupport_exp
        _ = (p.entropyInBase (LogBase.ofNat b hb)).toReal + (p e₀).toReal := by
          simpa [m] using
            shannonSupportExpectedLengthInNatBase_eq_entropy_of_kraft_eq_one b hb p hKeq
        _ ≤ (p.entropyInBase (LogBase.ofNat b hb)).toReal + 1 := by
          gcongr

/-- For a finite source law `p` and a radix `b ≥ 2`, there exists a prefix code over `Fin b`
whose expected length is at most the real base-`b` entropy of `p` plus one. -/
theorem exists_expectedLength_le_entropyInBase_add_one [Fintype E]
    (b : ℕ) (hb : 2 ≤ b) (p : PMF E) :
    ∃ C : PrefixCode (Fin b) E,
      C.expectedLength p ≤ (p.entropyInBase (LogBase.ofNat b hb)).toReal + 1 := by
  -- Realize the Kraft-feasible lengths with a prefix code.
  rcases exists_lengths_le_entropyInBase_add_one b hb p with ⟨ℓ, hKraft, hExp⟩
  rcases exists_of_kraft_sum_le_one b hb ℓ hKraft with ⟨C, hlen⟩
  refine ⟨C, ?_⟩
  -- Rewrite the expected code length using the exact codeword-length realization.
  calc
    C.expectedLength p = ∑ e : E, (p e).toReal * (ℓ e : ℝ) := by
      rw [PrefixCode.expectedLength_def]
      apply Finset.sum_congr rfl
      intro e he
      rw [hlen e]
    _ ≤ (p.entropyInBase (LogBase.ofNat b hb)).toReal + 1 := hExp

private theorem binaryEntropy_toReal_eq_entropyInBase_two [Fintype E] (p : PMF E) :
    (_root_.binaryEntropy p).toReal = (p.entropyInBase (LogBase.ofNat 2 le_rfl)).toReal := by
  simp only [_root_.binaryEntropy_toReal_eq_sum, PMF.entropyInBase_toReal_eq_sum, LogBase.ofNat,
    Nat.cast_ofNat]

/-- For any finite source law, the expected length of a binary prefix code is at least
the real value of the binary entropy. -/
theorem binaryEntropy_le_expectedLength [Fintype E] (p : PMF E) (C : PrefixCode Bool E) :
    (_root_.binaryEntropy p).toReal ≤ C.expectedLength p := by
  rw [binaryEntropy_toReal_eq_entropyInBase_two]
  simpa only [expectedLength_mapAlphabet] using
    entropyInBase_le_expectedLength 2 le_rfl p (C.mapAlphabet finTwoEquiv.symm)

/-- For any finite source law, some binary prefix code on the whole alphabet has expected
length at most the real value of the binary entropy plus one bit. -/
theorem exists_expectedLength_le_binaryEntropy_add_one [Fintype E] (p : PMF E) :
    ∃ C : PrefixCode Bool E, C.expectedLength p ≤ (_root_.binaryEntropy p).toReal + 1 := by
  rw [binaryEntropy_toReal_eq_entropyInBase_two]
  obtain ⟨C, hC⟩ := exists_expectedLength_le_entropyInBase_add_one 2 le_rfl p
  exact ⟨C.mapAlphabet finTwoEquiv, by simpa only [expectedLength_mapAlphabet] using hC⟩

/-- Each base-`2` logarithmic ratio controls the corresponding linear
mass deficit from below. -/
private theorem binaryLogRatio_term_lower_bound (a q : ℝ) (ha : 0 ≤ a) (hq : 0 < q) :
    ((Real.log 2)⁻¹) * (a - q) ≤ a * (Real.logb 2 a - Real.logb 2 q) := by
  by_cases ha0 : a = 0
  · subst ha0
    -- When the source mass vanishes, the right-hand side is zero and the left-hand side is
    -- nonpositive because the comparison mass is strictly positive.
    have hcoef_nonneg : 0 ≤ (Real.log 2)⁻¹ := by positivity
    have hleft : ((Real.log 2)⁻¹) * (0 - q) ≤ 0 := by
      nlinarith
    simpa using hleft
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (by simpa [eq_comm] using ha0)
    have hratio_pos : 0 < q / a := div_pos hq ha_pos
    have hlog_bound : Real.log (q / a) ≤ q / a - 1 :=
      Real.log_le_sub_one_of_pos hratio_pos
    have hneglog_bound : 1 - q / a ≤ -Real.log (q / a) := by
      linarith
    have hscaled :
        (a * (Real.log 2)⁻¹) * (1 - q / a) ≤
          (a * (Real.log 2)⁻¹) * (-Real.log (q / a)) := by
      exact mul_le_mul_of_nonneg_left hneglog_bound (by positivity)
    have hdiv : a * (q / a) = q := by
      field_simp [ha_pos.ne']
    have hratio : a * (1 - q / a) = a - q := by
      rw [mul_sub, hdiv]
      ring
    -- Rewrite the linear and logarithmic sides into the same ratio normal form.
    calc
      ((Real.log 2)⁻¹) * (a - q) = (a * (Real.log 2)⁻¹) * (1 - q / a) := by
        calc
          ((Real.log 2)⁻¹) * (a - q) = (Real.log 2)⁻¹ * (a * (1 - q / a)) := by
            rw [hratio]
          _ = (a * (Real.log 2)⁻¹) * (1 - q / a) := by ring
      _ ≤ (a * (Real.log 2)⁻¹) * (-Real.log (q / a)) := hscaled
      _ = a * (-Real.logb 2 (q / a)) := by
        rw [Real.logb]
        ring
      _ = a * (Real.logb 2 a - Real.logb 2 q) := by
        rw [Real.logb_div hq.ne' ha_pos.ne']
        ring

/-- Dividing a positive mass by two subtracts one from its base-two logarithm. -/
private theorem logb_half (x : ℝ) (hx : 0 < x) :
    Real.logb 2 (x / 2) = Real.logb 2 x - 1 := by
  -- The base-`2` logarithm turns division by `2` into subtraction of `1`.
  rw [Real.logb_div hx.ne' two_ne_zero]
  simp

/-- If a positive atom `x` is split in half, then the corresponding
cross-entropy contribution increases by exactly `x`. -/
private theorem neg_mul_logb_half (x : ℝ) (hx : 0 < x) :
    -x * Real.logb 2 (x / 2) = -x * Real.logb 2 x + x := by
  -- Substitute the logarithmic identity for halving and simplify the resulting linear term.
  rw [logb_half x hx]
  ring

/-- There is a strictly positive comparison mass function `q` on the full
alphabet whose total mass is at most `1` and whose binary cross-entropy exceeds the source entropy
by at most one bit. -/
theorem exists_pos_subprobability_logSum_le [Fintype E] (p : PMF E) :
    ∃ q : E → ℝ, (∀ e, 0 < q e) ∧ (∑ e : E, q e ≤ 1) ∧
      (-∑ e : E, (p e).toReal * Real.logb 2 (q e) ≤ (_root_.binaryEntropy p).toReal + 1) := by
  classical
  by_cases hfull : ∀ e, p e ≠ 0
  · let q : E → ℝ := fun e ↦ (p e).toReal
    refine ⟨q, ?_, ?_, ?_⟩
    · -- On the full-support branch, the source itself is already a strictly positive comparison law.
      intro e
      exact ENNReal.toReal_pos (hfull e) (p.apply_ne_top e)
    · -- The real masses of `p` sum to `1`.
      exact le_of_eq (by simpa [q] using p.sum_toReal_eq_one)
    · -- With `q = p`, the binary cross-entropy is exactly the binary entropy.
      have hEq : -∑ e : E, (p e).toReal * Real.logb 2 (q e) = (_root_.binaryEntropy p).toReal := by
        simpa [q] using (_root_.binaryEntropy_toReal_eq_sum p).symm
      linarith
  · have hpos_atom : ∃ e₀, 0 < (p e₀).toReal := by
      by_contra hnone
      have hsum_zero : (∑ e : E, (p e).toReal) = 0 := by
        apply Finset.sum_eq_zero
        intro e _
        exact le_antisymm (le_of_not_gt fun he ↦ hnone ⟨e, he⟩) ENNReal.toReal_nonneg
      have hsum_one : (∑ e : E, (p e).toReal) = 1 := p.sum_toReal_eq_one
      linarith
    rcases hpos_atom with ⟨e₀, he₀⟩
    let Z : Finset E := Finset.univ.filter fun e ↦ p e = 0
    let NZ : Finset E := Finset.univ.filter fun e ↦ p e ≠ 0
    let x : ℝ := (p e₀).toReal
    let δ : ℝ := x / (2 * (Z.card + 1))
    let q : E → ℝ := fun e ↦
      if p e = 0 then δ else if e = e₀ then x / 2 else (p e).toReal
    have hx_nonneg : 0 ≤ x := le_of_lt he₀
    have he₀_ne_zero : p e₀ ≠ 0 := by
      intro hp
      simp [hp] at he₀
    have he₀_mem_NZ : e₀ ∈ NZ := by
      simp [NZ, he₀_ne_zero]
    refine ⟨q, ?_, ?_, ?_⟩
    · -- Zero-mass symbols receive a tiny uniform reserve, while one positive atom is halved.
      intro e
      by_cases hp : p e = 0
      · simpa [q, hp, δ] using
          (div_pos he₀ (by positivity : (0 : ℝ) < 2 * (Z.card + 1)))
      · by_cases he : e = e₀
        · subst he
          simpa [q, he₀_ne_zero, x] using (half_pos he₀)
        · simpa [q, hp, he] using ENNReal.toReal_pos hp (p.apply_ne_top e)
    · -- Splitting over zero and nonzero symbols shows that the total mass stays at most `1`.
      have hsum_zero_part : Finset.sum Z q = (Z.card : ℝ) * δ := by
        calc
          Finset.sum Z q = Finset.sum Z (fun _ ↦ δ) := by
            apply Finset.sum_congr rfl
            intro e he
            have hp : p e = 0 := by simpa [Z] using he
            simp [q, hp]
          _ = (Z.card : ℝ) * δ := by simp
      have hsum_nonzero_p : Finset.sum NZ (fun e ↦ (p e).toReal) = 1 := by
        have hsplit :
            Finset.sum Z (fun e ↦ (p e).toReal) + Finset.sum NZ (fun e ↦ (p e).toReal) = 1 := by
          calc
            Finset.sum Z (fun e ↦ (p e).toReal) + Finset.sum NZ (fun e ↦ (p e).toReal) =
                ∑ e : E, (p e).toReal := by
              simpa [Z, NZ] using
                (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0)
                  (fun e ↦ (p e).toReal))
            _ = 1 := p.sum_toReal_eq_one
        have hzero_mass : Finset.sum Z (fun e ↦ (p e).toReal) = 0 := by
          calc
            Finset.sum Z (fun e ↦ (p e).toReal) = Finset.sum Z (fun _ ↦ (0 : ℝ)) := by
              apply Finset.sum_congr rfl
              intro e he
              have hp : p e = 0 := by simpa [Z] using he
              simp [hp]
            _ = 0 := by simp
        linarith
      have hsum_nonzero_part :
          Finset.sum NZ q = x / 2 + Finset.sum (NZ.erase e₀) (fun e ↦ (p e).toReal) := by
        calc
          Finset.sum NZ q = Finset.sum NZ (fun e ↦ if e = e₀ then x / 2 else (p e).toReal) := by
            apply Finset.sum_congr rfl
            intro e he
            have hp : p e ≠ 0 := by simpa [NZ] using he
            by_cases he : e = e₀
            · subst he
              simp [q, he₀_ne_zero, x]
            · simp [q, hp, he, x]
          _ = x / 2 + Finset.sum (NZ.erase e₀) (fun e ↦ (p e).toReal) := by
            have herase :
                Finset.sum (NZ.erase e₀) (fun e ↦ if e = e₀ then x / 2 else (p e).toReal) =
                  Finset.sum (NZ.erase e₀) (fun e ↦ (p e).toReal) := by
              apply Finset.sum_congr rfl
              intro e he
              have he' : e ≠ e₀ := (Finset.mem_erase.mp he).1
              simp [he']
            rw [← Finset.sum_erase_add NZ
              (fun e ↦ if e = e₀ then x / 2 else (p e).toReal) he₀_mem_NZ]
            rw [herase]
            simp [add_comm]
      have hsum_nonzero_split :
          Finset.sum (NZ.erase e₀) (fun e ↦ (p e).toReal) + x = 1 := by
        calc
          Finset.sum (NZ.erase e₀) (fun e ↦ (p e).toReal) + x =
              Finset.sum (NZ.erase e₀) (fun e ↦ (p e).toReal) + (p e₀).toReal := by
            rfl
          _ = Finset.sum NZ (fun e ↦ (p e).toReal) := by
            rw [Finset.sum_erase_add NZ (fun e ↦ (p e).toReal) he₀_mem_NZ]
          _ = 1 := hsum_nonzero_p
      have hreserve_le : (Z.card : ℝ) * δ ≤ x / 2 := by
        have hden_pos : 0 < (2 : ℝ) * (Z.card + 1) := by positivity
        dsimp [δ]
        rw [show ((Z.card : ℝ) * (x / (2 * (Z.card + 1 : ℝ))) : ℝ) =
            ((Z.card : ℝ) * x) / (2 * (Z.card + 1 : ℝ)) by ring]
        rw [div_le_iff₀ hden_pos]
        nlinarith
      calc
        ∑ e : E, q e = Finset.sum Z q + Finset.sum NZ q := by
          symm
          simpa [Z, NZ] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0) q)
        _ = (Z.card : ℝ) * δ + (x / 2 + Finset.sum (NZ.erase e₀) (fun e ↦ (p e).toReal)) := by
          rw [hsum_zero_part, hsum_nonzero_part]
        _ ≤ x / 2 + (x / 2 + Finset.sum (NZ.erase e₀) (fun e ↦ (p e).toReal)) := by
          gcongr
        _ = 1 := by
          linarith [hsum_nonzero_split]
    · -- Only the chosen atom changes its cross-entropy contribution; zero-mass symbols stay silent.
      let f : E → ℝ := fun e ↦ -(p e).toReal * Real.logb 2 (q e)
      let g : E → ℝ := fun e ↦ -(p e).toReal * Real.logb 2 ((p e).toReal)
      have hzero_f : Finset.sum Z f = 0 := by
        calc
          Finset.sum Z f = Finset.sum Z (fun _ ↦ (0 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro e he
            have hp : p e = 0 := by simpa [Z] using he
            simp [f, q, hp]
          _ = 0 := by simp
      have hzero_g : Finset.sum Z g = 0 := by
        calc
          Finset.sum Z g = Finset.sum Z (fun _ ↦ (0 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro e he
            have hp : p e = 0 := by simpa [Z] using he
            simp [g, hp]
          _ = 0 := by simp
      have hsum_f_nonzero :
          Finset.sum NZ f = Finset.sum NZ g + x := by
        calc
          Finset.sum NZ f =
              (-x * Real.logb 2 (x / 2)) + Finset.sum (NZ.erase e₀) g := by
            calc
              Finset.sum NZ f =
                  Finset.sum NZ (fun e ↦ if e = e₀ then -x * Real.logb 2 (x / 2) else g e) := by
                apply Finset.sum_congr rfl
                intro e he
                have hp : p e ≠ 0 := by simpa [NZ] using he
                by_cases he : e = e₀
                · subst he
                  simp [f, g, q, he₀_ne_zero, x]
                · simp [f, g, q, hp, he, x]
              _ = (-x * Real.logb 2 (x / 2)) + Finset.sum (NZ.erase e₀) g := by
                have herase :
                    Finset.sum (NZ.erase e₀)
                        (fun e ↦ if e = e₀ then -x * Real.logb 2 (x / 2) else g e) =
                      Finset.sum (NZ.erase e₀) g := by
                  apply Finset.sum_congr rfl
                  intro e he
                  have he' : e ≠ e₀ := (Finset.mem_erase.mp he).1
                  simp [he']
                rw [← Finset.sum_erase_add NZ
                  (fun e ↦ if e = e₀ then -x * Real.logb 2 (x / 2) else g e) he₀_mem_NZ]
                rw [herase]
                simp [add_comm]
          _ = (-x * Real.logb 2 x + x) + Finset.sum (NZ.erase e₀) g := by
            rw [neg_mul_logb_half x he₀]
          _ = Finset.sum NZ g + x := by
            rw [← Finset.sum_erase_add NZ g he₀_mem_NZ]
            simp [g, x]
            ring
      have hsum_f_all : (∑ e : E, f e) = Finset.sum NZ f := by
        calc
          ∑ e : E, f e = Finset.sum Z f + Finset.sum NZ f := by
            symm
            simpa [Z, NZ, f] using
              (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0) f)
          _ = Finset.sum NZ f := by simp [hzero_f]
      have hsum_g_all : (∑ e : E, g e) = Finset.sum NZ g := by
        calc
          ∑ e : E, g e = Finset.sum Z g + Finset.sum NZ g := by
            symm
            simpa [Z, NZ, g] using
              (Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ p e = 0) g)
          _ = Finset.sum NZ g := by simp [hzero_g]
      have hcross_eq : -∑ e : E, (p e).toReal * Real.logb 2 (q e) = (_root_.binaryEntropy p).toReal + x := by
        have hsum_g_eq : ∑ e : E, g e = (_root_.binaryEntropy p).toReal := by
          simpa [g] using (_root_.binaryEntropy_toReal_eq_sum p).symm
        calc
          -∑ e : E, (p e).toReal * Real.logb 2 (q e) = ∑ e : E, f e := by simp [f]
          _ = Finset.sum NZ f := hsum_f_all
          _ = Finset.sum NZ g + x := hsum_f_nonzero
          _ = ∑ e : E, g e + x := by rw [← hsum_g_all]
          _ = (_root_.binaryEntropy p).toReal + x := by rw [hsum_g_eq]
      have hx_le_one : x ≤ 1 := by
        calc
          x = (p e₀).toReal := rfl
          _ ≤ ∑ e : E, (p e).toReal := by
            simpa using
              Finset.single_le_sum (fun e _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ e₀)
          _ = 1 := p.sum_toReal_eq_one
      linarith [hcross_eq, hx_le_one]

end InformationTheory.PrefixCode
