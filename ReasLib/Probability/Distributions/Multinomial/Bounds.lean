/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Combinatorics.Multinomial
public import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Multinomial histogram bounds

The multinomial weights of histograms of size `n` sum to one. For a
histogram on `m` categories, the probability of seeing that histogram
under sampling from its own empirical frequencies is at least
`(n + 1)⁻ᵐ` for positive `n`. The proof splits off one category at a
time and bounds the binomial mass at the count that matches its mean.
This is the lower bound for empirical distributions in the case when
the sampling law equals the target empirical law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

public section

open scoped BigOperators ENNReal NNReal

noncomputable section

universe u

namespace ProbabilityTheory

/-- The combinatorial lower prefactor `(n + 1)^{-#S}`. -/
@[expose] def empiricalLowerPrefactor (S : Type u) [Fintype S] (n : ℕ) : ENNReal :=
  ((n + 1 : ℕ) : ENNReal)⁻¹ ^ Fintype.card S

/-- Expanding `empiricalLowerPrefactor S n` gives the finite product form of `(n + 1)^{-#S}`. -/
theorem empiricalLowerPrefactor_def (S : Type u) [Fintype S] (n : ℕ) :
    empiricalLowerPrefactor S n =
      Finset.univ.prod fun _ : Fin (Fintype.card S) ↦ ((n + 1 : ℕ) : ENNReal)⁻¹ := by
  rw [empiricalLowerPrefactor]
  exact (Fin.prod_const (Fintype.card S) (((n + 1 : ℕ) : ENNReal)⁻¹)).symm

/-- The multinomial weights on all encoded histograms of total mass `n`
sum to `1`. -/
theorem multinomialHistogramMass_sum_eq_one
    {m n : ℕ} (p : PMF (Fin m)) :
    Finset.sum (Finset.piAntidiag Finset.univ n)
        (fun ℓ ↦ (Nat.multinomial Finset.univ ℓ : ENNReal) * ∏ i : Fin m, p i ^ ℓ i) = 1 := by
  have hp_sum : ∑ i : Fin m, p i = 1 := by
    simpa using ((tsum_fintype fun i : Fin m ↦ p i).symm.trans p.tsum_coe)
  -- Proof comment: expand `(∑ i, p i)^n` by the multinomial theorem and use that a PMF has total
  -- mass `1`.
  calc
    Finset.sum (Finset.piAntidiag Finset.univ n)
        (fun ℓ ↦ (Nat.multinomial Finset.univ ℓ : ENNReal) * ∏ i : Fin m, p i ^ ℓ i)
      = (∑ i : Fin m, p i) ^ n := by
          symm
          simpa using
            (Finset.sum_pow_eq_sum_piAntidiag
              (s := Finset.univ)
              (f := fun i : Fin m ↦ (p i : ENNReal))
              n)
    _ = 1 ^ n := by
          rw [hp_sum]
    _ = 1 := by
          simp

/-- If one atom of a finite PMF dominates all the others, then that atom
is at least the uniform average `1 / Fintype.card α`. -/
private theorem pmfValue_ge_inv_card_of_ge_all {α : Type*} [Fintype α]
    (p : PMF α) (a : α) (hmax : ∀ b : α, p b ≤ p a) :
    ((Fintype.card α : ℕ) : ENNReal)⁻¹ ≤ p a := by
  have hsum : ∑ b : α, p b = (1 : ENNReal) := by
    -- Proof comment: on a finite state space, the PMF sum is the finite sum of all atom masses.
    simpa only [tsum_fintype] using p.tsum_coe
  have hle : ∑ b : α, p b ≤ ∑ _b : α, p a := by
    -- Proof comment: replace each atom by the dominating value `p a`.
    exact Finset.sum_le_sum fun b _ ↦ hmax b
  have hmul : (1 : ENNReal) ≤ (Fintype.card α : ENNReal) * p a := by
    -- Proof comment: the dominating value controls the whole finite sum by `card α` copies of
    -- itself.
    rw [← hsum]
    simpa [nsmul_eq_mul] using hle
  have hcard_ne_zero : ((Fintype.card α : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos_iff.mpr ⟨a⟩) : Fintype.card α ≠ 0)
  exact
    (ENNReal.inv_le_iff_le_mul (fun _ ↦ hcard_ne_zero) (by simp)).2 hmul

/-- A dominant encoded histogram mass is bounded below by the prefactor
`(n + 1)^{-m}` coming from the number of possible encoded histograms. -/
private theorem encodedHistogramMass_ge_lowerPrefactor_of_ge_all {m n : ℕ}
    (p : PMF {ℓ : Fin m → ℕ // ∑ i, ℓ i = n})
    (k : {ℓ : Fin m → ℕ // ∑ i, ℓ i = n})
    (hmax : ∀ ℓ : {ℓ : Fin m → ℕ // ∑ i, ℓ i = n}, p ℓ ≤ p k) :
    empiricalLowerPrefactor (Fin m) n ≤ p k := by
  classical
  let histogramFintype : Fintype {ℓ : Fin m → ℕ // ∑ i, ℓ i = n} :=
    Fintype.ofFinset (Finset.piAntidiag Finset.univ n) (fun histogram ↦ by
      change histogram ∈ Finset.piAntidiag Finset.univ n ↔ ∑ i, histogram i = n
      constructor
      · exact fun h ↦ (Finset.mem_piAntidiag.mp h).1
      · exact fun h ↦ Finset.mem_piAntidiag.mpr ⟨h, fun i _ ↦ Finset.mem_univ i⟩)
  have havg :
      ((@Fintype.card _ histogramFintype : ℕ) : ENNReal)⁻¹ ≤ p k :=
    @pmfValue_ge_inv_card_of_ge_all _ histogramFintype p k hmax
  have hcard : @Fintype.card _ histogramFintype ≤ (n + 1) ^ m :=
    (@Nat.card_eq_fintype_card _ histogramFintype) ▸ Fin.card_histograms_le m n
  have hinv :
      (((n + 1) ^ m : ℕ) : ENNReal)⁻¹ ≤
        ((@Fintype.card _ histogramFintype : ℕ) : ENNReal)⁻¹ := by
    exact ENNReal.inv_le_inv' (by exact_mod_cast hcard)
  -- Proof comment: a dominant atom is at least the reciprocal of the histogram family size, and
  -- that family size is at most `(n + 1)^m`.
  simpa [empiricalLowerPrefactor, ENNReal.inv_pow] using le_trans hinv havg

/-- Splitting a multinomial coefficient along the first coordinate of
`Fin (m + 1)` produces the expected binomial head factor and the tail multinomial coefficient. -/
private theorem multinomialFinSuccSplit (m n r : ℕ) (k : Fin m → ℕ)
    (hk : r + ∑ i : Fin m, k i = n) :
    Nat.multinomial Finset.univ (Fin.cons r k) = n.choose r * Nat.multinomial Finset.univ k := by
  let k' : Fin (m + 1) → ℕ := Fin.cons r k
  let p : ℕ := ∏ i : Fin m, Nat.factorial (k i)
  have hp_pos : 0 < Nat.factorial r * p := by
    -- Proof comment: factorials are positive, so we can cancel the common denominator after
    -- rewriting both multinomial coefficients via `Nat.multinomial_spec`.
    refine Nat.mul_pos (Nat.factorial_pos _) ?_
    refine Finset.prod_pos ?_
    intro i _
    exact Nat.factorial_pos _
  have hprod :
      (∏ i : Fin (m + 1), Nat.factorial (k' i)) =
        Nat.factorial r * p := by
    -- Proof comment: the factorial product over `Fin (m + 1)` splits into the head factorial and
    -- the tail factorial product over `Fin m`.
    simp [k', p, Fin.prod_univ_succ]
  have hsum : ∑ i : Fin (m + 1), k' i = n := by
    -- Proof comment: the multinomial total is the head count `r` plus the tail total.
    simpa [k', Fin.sum_univ_succ] using hk
  have htailSpec :
      Nat.factorial (∑ i : Fin m, k i) = p * Nat.multinomial Finset.univ k := by
    -- Proof comment: this is the tail multinomial coefficient written with the shared
    -- denominator abbreviation `p`.
    simpa [p, mul_comm, mul_left_comm, mul_assoc] using
      (Nat.multinomial_spec (s := Finset.univ) (f := k)).symm
  apply Nat.mul_left_cancel hp_pos
  -- Proof comment: convert both multinomial coefficients to factorial form, then identify the
  -- common binomial factor `n.choose r` via `Nat.add_choose_mul_factorial_mul_factorial`.
  calc
    (Nat.factorial r * p) * Nat.multinomial Finset.univ (Fin.cons r k)
        = (∏ i : Fin (m + 1), Nat.factorial (k' i)) *
            Nat.multinomial Finset.univ (Fin.cons r k) := by
            rw [hprod]
    _ = Nat.factorial (∑ i : Fin (m + 1), k' i) := by
          simpa [k'] using (Nat.multinomial_spec (s := Finset.univ) (f := k'))
    _ = Nat.factorial n := by
          rw [hsum]
    _ = n.choose r * (Nat.factorial (∑ i : Fin m, k i) * Nat.factorial r) := by
          have htotal : (∑ i : Fin m, k i) + r = n := by omega
          simpa only [htotal, mul_assoc] using
            (Nat.add_choose_mul_factorial_mul_factorial (∑ i : Fin m, k i) r).symm
    _ = n.choose r * (Nat.factorial r * (p * Nat.multinomial Finset.univ k)) := by
          rw [htailSpec]
          dsimp [p]
          ac_rfl
    _ = (Nat.factorial r * p) * (n.choose r * Nat.multinomial Finset.univ k) := by
          ac_rfl

/-- On `Fin (m + 1)`, the lower prefactor splits into one head factor and
the tail prefactor on `Fin m`. -/
private theorem empiricalLowerPrefactor_finSucc (m n : ℕ) :
    empiricalLowerPrefactor (Fin (m + 1)) n =
      ((n + 1 : ℕ) : ENNReal)⁻¹ * empiricalLowerPrefactor (Fin m) n := by
  -- Proof comment: this is the power identity `a^(m + 1) = a * a^m` for the common base
  -- `((n + 1 : ℕ) : ENNReal)⁻¹`.
  simp [empiricalLowerPrefactor, pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- The self-binomial parameter `r / n` lies in `[0, 1]` whenever
`r ≤ n` and `n ≠ 0`. -/
private theorem selfBinomialParameter_le_one {n r : ℕ} (hn : n ≠ 0) (hr : r ≤ n) :
    ((r : NNReal) / (n : NNReal) : NNReal) ≤ 1 := by
  -- Proof comment: divide the inequality `r ≤ n` by the nonnegative denominator `n`.
  exact div_le_one_of_le₀ (by exact_mod_cast hr) (by positivity)

/-- Complementing the self-binomial parameter rewrites to the normalized
tail count `(n - r) / n`. -/
private theorem selfBinomialParameter_compl {n r : ℕ} (hn : n ≠ 0) (hr : r ≤ n) :
    (1 - ((r : NNReal) / (n : NNReal) : NNReal)) = ((n - r : ℕ) : NNReal) / (n : NNReal) := by
  have hle : ((r : NNReal) / (n : NNReal) : NNReal) ≤ 1 :=
    selfBinomialParameter_le_one hn hr
  have hn' : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  apply NNReal.coe_injective
  -- Proof comment: after coercing to `ℝ`, this is the elementary identity
  -- `1 - r / n = (n - r) / n`.
  rw [NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
    NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_sub hr]
  field_simp [hn']

/-- The binomial parameter `r / n` in `NNReal` coerces to the ratio of the
same counts in `ENNReal` when `n ≠ 0`. -/
private theorem selfBinomialOwnerRatio_eq_countRatio {n r : ℕ} (hn : n ≠ 0) :
    ((((r : NNReal) / (n : NNReal) : NNReal) : ENNReal)) =
      (((r : ℕ) : ENNReal) / (n : ENNReal)) := by
  exact ENNReal.coe_div (by exact_mod_cast hn)

/-- Before the realized count `r`, the binomial coefficient relation
forces the head factor `r` to dominate the tail factor `n - r`. -/
private theorem choose_mul_tail_le_choose_succ_mul_head {n r j : ℕ}
    (hj : j < r) (hr : r ≤ n) :
    (n.choose j) * (n - r) ≤ (n.choose (j + 1)) * r := by
  have htail : n - r ≤ n - j := by
    omega
  have hhead : j + 1 ≤ r := by
    omega
  calc
    (n.choose j) * (n - r) ≤ (n.choose j) * (n - j) := by
      exact Nat.mul_le_mul_left _ htail
    _ = (n.choose (j + 1)) * (j + 1) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (Nat.choose_succ_right_eq n j).symm
    _ ≤ (n.choose (j + 1)) * r := by
      exact Nat.mul_le_mul_left _ hhead

/-- After the realized count `r`, the complementary tail factor `n - r`
dominates the head factor `r`. -/
private theorem choose_succ_mul_head_le_choose_mul_tail {n r j : ℕ}
    (hrj : r ≤ j) (hj : j < n) :
    (n.choose (j + 1)) * r ≤ (n.choose j) * (n - r) := by
  have hhead : r ≤ j + 1 := by
    omega
  have htail : n - j ≤ n - r := by
    omega
  calc
    (n.choose (j + 1)) * r ≤ (n.choose (j + 1)) * (j + 1) := by
      exact Nat.mul_le_mul_left _ hhead
    _ = (n.choose j) * (n - j) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.choose_succ_right_eq n j
    _ ≤ (n.choose j) * (n - r) := by
      exact Nat.mul_le_mul_left _ htail

/-- The `j`-th atom of the binomial law with self-parameter `r / n`. -/
private def binomialSelfMass (n r j : ℕ) : ENNReal :=
  (n.choose j : ENNReal) *
    (((r : ℕ) : ENNReal) / (n : ENNReal)) ^ j *
      ((((n - r : ℕ) : ENNReal) / (n : ENNReal)) ^ (n - j))

/-- Before the realized count `r`, the self-binomial mass is monotone
nondecreasing along adjacent Pascal-row steps. -/
private theorem binomialSelfMass_adjacent_le {n r j : ℕ}
    (hn : n ≠ 0) (hr : r ≤ n) (hj : j < r) :
    binomialSelfMass n r j ≤ binomialSelfMass n r (j + 1) := by
  let a : ENNReal := ((r : ℕ) : ENNReal) / (n : ENNReal)
  let b : ENNReal := ((n - r : ℕ) : ENNReal) / (n : ENNReal)
  have hsplit : n - j = (n - (j + 1)) + 1 := by
    omega
  have hinnerNat :
      (n.choose j) * (n - r) ≤ (n.choose (j + 1)) * r :=
    choose_mul_tail_le_choose_succ_mul_head (n := n) (r := r) (j := j) hj hr
  have hinner :
      (n.choose j : ENNReal) * b ≤ (n.choose (j + 1) : ENNReal) * a := by
    have hcast :
        ((((n.choose j) * (n - r) : ℕ) : ENNReal)) ≤
          ((((n.choose (j + 1)) * r : ℕ) : ENNReal)) := by
      exact_mod_cast hinnerNat
    have hlhs :
        (n.choose j : ENNReal) * b =
          ((((n.choose j) * (n - r) : ℕ) : ENNReal) / (n : ENNReal)) := by
      dsimp [b]
      calc
        (n.choose j : ENNReal) * (((n - r : ℕ) : ENNReal) / (n : ENNReal))
          = (n : ENNReal)⁻¹ * ((n.choose j : ENNReal) * ((n - r : ℕ) : ENNReal)) := by
              rw [ENNReal.div_eq_inv_mul]
              ac_rfl
        _ = ((((n.choose j) * (n - r) : ℕ) : ENNReal) / (n : ENNReal)) := by
              rw [ENNReal.div_eq_inv_mul]
              norm_num [Nat.cast_mul]
    have hrhs :
        (n.choose (j + 1) : ENNReal) * a =
          ((((n.choose (j + 1)) * r : ℕ) : ENNReal) / (n : ENNReal)) := by
      dsimp [a]
      calc
        (n.choose (j + 1) : ENNReal) * (((r : ℕ) : ENNReal) / (n : ENNReal))
          = (n : ENNReal)⁻¹ * ((n.choose (j + 1) : ENNReal) * ((r : ℕ) : ENNReal)) := by
              rw [ENNReal.div_eq_inv_mul]
              ac_rfl
        _ = ((((n.choose (j + 1)) * r : ℕ) : ENNReal) / (n : ENNReal)) := by
              rw [ENNReal.div_eq_inv_mul]
              norm_num [Nat.cast_mul]
    rw [hlhs, hrhs]
    exact ENNReal.div_le_div_right hcast (n : ENNReal)
  -- Proof comment: isolate the common factor `a^j * b^(n - (j + 1))`, then compare the remaining
  -- adjacent Pascal-row terms via the already separated natural-number inequality.
  calc
    binomialSelfMass n r j
      = (a ^ j * b ^ (n - (j + 1))) * ((n.choose j : ENNReal) * b) := by
          simp [binomialSelfMass, a, b, hsplit, pow_add, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ (a ^ j * b ^ (n - (j + 1))) * ((n.choose (j + 1) : ENNReal) * a) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (mul_le_mul_right' hinner (a ^ j * b ^ (n - (j + 1))))
    _ = binomialSelfMass n r (j + 1) := by
          simp [binomialSelfMass, a, b, pow_succ, mul_assoc, mul_left_comm, mul_comm]

/-- After the realized count `r`, the self-binomial mass is monotone
nonincreasing along adjacent Pascal-row steps. -/
private theorem binomialSelfMass_adjacent_ge {n r j : ℕ}
    (hn : n ≠ 0) (hr : r ≤ n) (hrj : r ≤ j) (hj : j < n) :
    binomialSelfMass n r (j + 1) ≤ binomialSelfMass n r j := by
  let a : ENNReal := ((r : ℕ) : ENNReal) / (n : ENNReal)
  let b : ENNReal := ((n - r : ℕ) : ENNReal) / (n : ENNReal)
  have hsplit : n - j = (n - (j + 1)) + 1 := by
    omega
  have hinnerNat :
      (n.choose (j + 1)) * r ≤ (n.choose j) * (n - r) :=
    choose_succ_mul_head_le_choose_mul_tail (n := n) (r := r) (j := j) hrj hj
  have hinner :
      (n.choose (j + 1) : ENNReal) * a ≤ (n.choose j : ENNReal) * b := by
    have hcast :
        ((((n.choose (j + 1)) * r : ℕ) : ENNReal)) ≤
          ((((n.choose j) * (n - r) : ℕ) : ENNReal)) := by
      exact_mod_cast hinnerNat
    have hlhs :
        (n.choose (j + 1) : ENNReal) * a =
          ((((n.choose (j + 1)) * r : ℕ) : ENNReal) / (n : ENNReal)) := by
      dsimp [a]
      calc
        (n.choose (j + 1) : ENNReal) * (((r : ℕ) : ENNReal) / (n : ENNReal))
          = (n : ENNReal)⁻¹ * ((n.choose (j + 1) : ENNReal) * ((r : ℕ) : ENNReal)) := by
              rw [ENNReal.div_eq_inv_mul]
              ac_rfl
        _ = ((((n.choose (j + 1)) * r : ℕ) : ENNReal) / (n : ENNReal)) := by
              rw [ENNReal.div_eq_inv_mul]
              norm_num [Nat.cast_mul]
    have hrhs :
        (n.choose j : ENNReal) * b =
          ((((n.choose j) * (n - r) : ℕ) : ENNReal) / (n : ENNReal)) := by
      dsimp [b]
      calc
        (n.choose j : ENNReal) * (((n - r : ℕ) : ENNReal) / (n : ENNReal))
          = (n : ENNReal)⁻¹ * ((n.choose j : ENNReal) * ((n - r : ℕ) : ENNReal)) := by
              rw [ENNReal.div_eq_inv_mul]
              ac_rfl
        _ = ((((n.choose j) * (n - r) : ℕ) : ENNReal) / (n : ENNReal)) := by
              rw [ENNReal.div_eq_inv_mul]
              norm_num [Nat.cast_mul]
    rw [hlhs, hrhs]
    exact ENNReal.div_le_div_right hcast (n : ENNReal)
  -- Proof comment: factor out the same common tail term as in the increasing branch, then apply
  -- the adjacent Pascal-row comparison in the opposite direction.
  calc
    binomialSelfMass n r (j + 1)
      = (a ^ j * b ^ (n - (j + 1))) * ((n.choose (j + 1) : ENNReal) * a) := by
          simp [binomialSelfMass, a, b, pow_succ, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ (a ^ j * b ^ (n - (j + 1))) * ((n.choose j : ENNReal) * b) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (mul_le_mul_right' hinner (a ^ j * b ^ (n - (j + 1))))
    _ = binomialSelfMass n r j := by
          simp [binomialSelfMass, a, b, hsplit, pow_add, mul_assoc, mul_left_comm, mul_comm]

/-- The self-binomial atom at `r` dominates every other atom in the same
row. -/
private theorem binomialSelfMass_isMode {n r j : ℕ}
    (hn : n ≠ 0) (hr : r ≤ n) (hj : j ≤ n) :
    binomialSelfMass n r j ≤ binomialSelfMass n r r := by
  have hleft :
      ∀ d : ℕ, d ≤ r → binomialSelfMass n r (r - d) ≤ binomialSelfMass n r r := by
    intro d hd
    induction d with
    | zero =>
        simp
    | succ d ih =>
        have hd' : d ≤ r := Nat.le_trans (Nat.le_succ d) hd
        have hstep :
            binomialSelfMass n r (r - (d + 1)) ≤ binomialSelfMass n r (r - d) := by
          have hjlt : r - (d + 1) < r := by
            omega
          have hsub : r - (d + 1) + 1 = r - d := by
            omega
          simpa [hsub] using
            binomialSelfMass_adjacent_le (n := n) (r := r) (j := r - (d + 1)) hn hr hjlt
        exact hstep.trans (ih hd')
  have hright :
      ∀ d : ℕ, r + d ≤ n → binomialSelfMass n r (r + d) ≤ binomialSelfMass n r r := by
    intro d hd
    induction d with
    | zero =>
        simp
    | succ d ih =>
        have hd' : r + d ≤ n := by omega
        have hstep :
            binomialSelfMass n r (r + (d + 1)) ≤ binomialSelfMass n r (r + d) := by
          have hjlt : r + d < n := by omega
          have hrj : r ≤ r + d := by omega
          simpa [Nat.add_assoc] using
            binomialSelfMass_adjacent_ge (n := n) (r := r) (j := r + d) hn hr hrj hjlt
        exact hstep.trans (ih hd')
  by_cases hjr : j ≤ r
  · let d := r - j
    have hd : d ≤ r := Nat.sub_le _ _
    have hEq : r - d = j := by
      dsimp [d]
      omega
    simpa [d, hEq] using hleft d hd
  · let d := j - r
    have hd : r + d ≤ n := by
      dsimp [d]
      omega
    have hEq : r + d = j := by
      dsimp [d]
      omega
    simpa [d, hEq] using hright d hd

/-- `binomialSelfMass` is the owner `PMF.binomial` atom at the same
coordinate. -/
private theorem binomialSelfMass_eq_binomial_apply {n r j : ℕ}
    (hn : n ≠ 0) (hr : r ≤ n) (hj : j ≤ n) :
    binomialSelfMass n r j =
      PMF.binomial (((r : NNReal) / (n : NNReal) : NNReal))
        (selfBinomialParameter_le_one hn hr) n (Fin.ofNat (n + 1) j) := by
  have hhead :
      ((((r : NNReal) / (n : NNReal) : NNReal) : ENNReal)) =
        (((r : ℕ) : ENNReal) / (n : ENNReal)) :=
    selfBinomialOwnerRatio_eq_countRatio (n := n) (r := r) hn
  have htail :
      ((((1 - ((r : NNReal) / (n : NNReal) : NNReal)) : NNReal) : ENNReal)) =
        (((n - r : ℕ) : ENNReal) / (n : ENNReal)) := by
    -- Proof comment: the owner complement parameter is the same normalized tail count.
    simpa [selfBinomialParameter_compl (n := n) (r := r) hn hr] using
      (selfBinomialOwnerRatio_eq_countRatio (n := n) (r := n - r) hn)
  -- The binomial atom formula uses the natural head and tail exponents `j` and `n - j`.
  calc
    binomialSelfMass n r j
      = ((((r : NNReal) / (n : NNReal) : NNReal) : ENNReal)) ^ j *
          ((((1 - ((r : NNReal) / (n : NNReal) : NNReal)) : NNReal) : ENNReal) ^ (n - j)) *
            (n.choose j : ℕ) := by
              rw [binomialSelfMass, hhead, htail]
              ac_rfl
    _ = PMF.binomial (((r : NNReal) / (n : NNReal) : NNReal))
          (selfBinomialParameter_le_one hn hr) n (Fin.ofNat (n + 1) j) := by
            let p : NNReal := (r : NNReal) / (n : NNReal)
            have hp : p ≤ 1 := selfBinomialParameter_le_one hn hr
            have hcompl : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hp)
            have hcast : ((1 - p : NNReal) : ℝ) = 1 - (p : ℝ) := by
              simpa only [NNReal.coe_one] using NNReal.coe_sub hp
            rw [← PMF.binomial_apply_of_le hj hp, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hcompl,
              ← hcast, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
            ac_rfl

/-- The realized self-binomial atom is at least the reciprocal of the
support size `n + 1`. -/
private theorem binomialSelfMass_ge_inv_succ {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≤ n) :
    ((n + 1 : ℕ) : ENNReal)⁻¹ ≤ binomialSelfMass n r r := by
  let p : PMF (Fin (n + 1)) :=
    PMF.binomial (((r : NNReal) / (n : NNReal) : NNReal)) (selfBinomialParameter_le_one hn hr) n
  have hmax : ∀ b : Fin (n + 1), p b ≤ p (Fin.ofNat (n + 1) r) := by
    intro b
    have hb : (b : ℕ) ≤ n := Nat.le_of_lt_succ b.2
    -- Proof comment: transport the mode estimate for the custom self-binomial formula to the
    -- owner PMF coordinates via `binomialSelfMass_eq_binomial_apply`.
    calc
      p b = binomialSelfMass n r b := by
        simpa [p] using
          (binomialSelfMass_eq_binomial_apply (n := n) (r := r) (j := b) hn hr hb).symm
      _ ≤ binomialSelfMass n r r := binomialSelfMass_isMode hn hr hb
      _ = p (Fin.ofNat (n + 1) r) := by
        simpa [p] using
          (binomialSelfMass_eq_binomial_apply (n := n) (r := r) (j := r) hn hr hr)
  -- Proof comment: a maximal atom of a finite PMF is at least the reciprocal of the support
  -- size, here `n + 1`.
  calc
    ((n + 1 : ℕ) : ENNReal)⁻¹ = ((Fintype.card (Fin (n + 1)) : ℕ) : ENNReal)⁻¹ := by simp
    _ ≤ p (Fin.ofNat (n + 1) r) := pmfValue_ge_inv_card_of_ge_all p (Fin.ofNat (n + 1) r) hmax
    _ = binomialSelfMass n r r := by
      simpa [p] using
        (binomialSelfMass_eq_binomial_apply (n := n) (r := r) (j := r) hn hr hr).symm

/-- The lower prefactor is antitone in the sample size parameter. -/
private theorem empiricalLowerPrefactor_antitone (m a b : ℕ) (hab : a ≤ b) :
    empiricalLowerPrefactor (Fin m) b ≤ empiricalLowerPrefactor (Fin m) a := by
  have hbase :
      (((b + 1 : ℕ) : ENNReal)⁻¹) ≤ (((a + 1 : ℕ) : ENNReal)⁻¹) := by
    exact ENNReal.inv_le_inv' (by exact_mod_cast Nat.succ_le_succ hab)
  -- Proof comment: both prefactors are powers of the same inverse base, so antitonicity in `n`
  -- reduces to antitonicity of the inverse base itself.
  simpa [empiricalLowerPrefactor] using (ENNReal.pow_le_pow_left (n := m) hbase)

/-- Factoring each tail coordinate ratio `k i / n` through the normalized
tail mass `(n - r) / n` pulls out the common power `((n - r) / n)^(n - r)` from the whole
product. -/
private theorem tailCountProductFactor {m n r : ℕ} (k : Fin m → ℕ)
    (hsum_tail : ∑ i, k i = n - r) (htail : n - r ≠ 0) :
    ∏ i : Fin m, (((k i : ℕ) : ENNReal) / (n : ENNReal)) ^ k i =
      ((((n - r : ℕ) : ENNReal) / (n : ENNReal)) ^ (n - r)) *
        ∏ i : Fin m, (((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ k i := by
  have htailENN : ((n - r : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast htail
  -- Proof comment: rewrite each factor `k i / n` as the common tail ratio `((n - r) / n)` times
  -- the normalized tail coordinate `k i / (n - r)`.
  calc
    ∏ i : Fin m, (((k i : ℕ) : ENNReal) / (n : ENNReal)) ^ k i
      = ∏ i : Fin m,
          (((((n - r : ℕ) : ENNReal) / (n : ENNReal)) *
              (((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal))) ^ k i) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            congr 1
            symm
            calc
              (((n - r : ℕ) : ENNReal) / (n : ENNReal)) *
                  (((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal))
                  = (n : ENNReal)⁻¹ *
                      (((n - r : ℕ) : ENNReal) *
                        ((((n - r : ℕ) : ENNReal)⁻¹) * ((k i : ℕ) : ENNReal))) := by
                          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
                          ac_rfl
              _ = (n : ENNReal)⁻¹ * ((k i : ENNReal)) := by
                    rw [ENNReal.mul_inv_cancel_left htailENN (ENNReal.natCast_ne_top _)]
              _ = (((k i : ℕ) : ENNReal) / (n : ENNReal)) := by
                    rw [ENNReal.div_eq_inv_mul]
    _ = ∏ i : Fin m,
          ((((n - r : ℕ) : ENNReal) / (n : ENNReal)) ^ k i) *
            ((((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ k i) := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          rw [mul_pow]
    _ = (∏ i : Fin m, ((((n - r : ℕ) : ENNReal) / (n : ENNReal)) ^ k i)) *
          ∏ i : Fin m, ((((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ k i) := by
          rw [Finset.prod_mul_distrib]
    _ = ((((n - r : ℕ) : ENNReal) / (n : ENNReal)) ^ (∑ i : Fin m, k i)) *
          ∏ i : Fin m, ((((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ k i) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ = ((((n - r : ℕ) : ENNReal) / (n : ENNReal)) ^ (n - r)) *
          ∏ i : Fin m, ((((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ k i) := by
          rw [hsum_tail]

/-- Splitting the encoded self-histogram at the first coordinate factors
the mass into the self-binomial head and the normalized tail self-histogram mass. -/
private theorem encodedSelfHistogramMassFinSuccFactor {m n r : ℕ} (k : Fin m → ℕ)
    (hk : r + ∑ i : Fin m, k i = n) (htail : n - r ≠ 0) :
    (Nat.multinomial Finset.univ (Fin.cons r k) : ENNReal) *
        ∏ i : Fin (m + 1),
          (((((Fin.cons r k : Fin (m + 1) → ℕ) i) : ℕ) : ENNReal) / (n : ENNReal)) ^
            (((Fin.cons r k : Fin (m + 1) → ℕ) i) : ℕ)
      =
    binomialSelfMass n r r *
      ((Nat.multinomial Finset.univ k : ENNReal) *
        ∏ i : Fin m, (((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ k i) := by
  have hsum_tail : ∑ i : Fin m, k i = n - r := by
    omega
  -- Proof comment: split the head coordinate off from both the multinomial coefficient and the
  -- histogram product, then rewrite the tail product with `tailCountProductFactor`.
  calc
    (Nat.multinomial Finset.univ (Fin.cons r k) : ENNReal) *
        ∏ i : Fin (m + 1),
          (((((Fin.cons r k : Fin (m + 1) → ℕ) i) : ℕ) : ENNReal) / (n : ENNReal)) ^
            (((Fin.cons r k : Fin (m + 1) → ℕ) i) : ℕ)
      = ((n.choose r : ENNReal) * (Nat.multinomial Finset.univ k : ENNReal)) *
          ((((r : ℕ) : ENNReal) / (n : ENNReal)) ^ r *
            ∏ i : Fin m, (((k i : ℕ) : ENNReal) / (n : ENNReal)) ^ k i) := by
            rw [multinomialFinSuccSplit m n r k hk]
            simp [Fin.prod_univ_succ, mul_assoc, mul_left_comm, mul_comm]
    _ = ((n.choose r : ENNReal) *
          ((((r : ℕ) : ENNReal) / (n : ENNReal)) ^ r) *
          ((((n - r : ℕ) : ENNReal) / (n : ENNReal)) ^ (n - r))) *
        ((Nat.multinomial Finset.univ k : ENNReal) *
          ∏ i : Fin m, (((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ k i) := by
          rw [tailCountProductFactor k hsum_tail htail]
          ac_rfl
    _ = binomialSelfMass n r r *
        ((Nat.multinomial Finset.univ k : ENNReal) *
          ∏ i : Fin m, (((k i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ k i) := by
          simp [binomialSelfMass, mul_assoc, mul_left_comm, mul_comm]

/-- The self-law exact histogram mass is bounded below by the combinatorial
prefactor `(n + 1)^{-m}`. -/
theorem multinomial_selfMass_ge_lowerPrefactor :
    ∀ {m n : ℕ} (k : Fin m → ℕ), (∑ i, k i = n) →
      empiricalLowerPrefactor (Fin m) n ≤
        (Nat.multinomial Finset.univ k : ENNReal) *
          ∏ i : Fin m, (((k i : ℕ) : ENNReal) / (n : ENNReal)) ^ k i
  | 0, n, k, hk => by
      have hn0 : n = 0 := by simpa using hk.symm
      subst n
      simp [empiricalLowerPrefactor]
  | m + 1, n, k, hk => by
      let r : ℕ := k 0
      let kTail : Fin m → ℕ := fun i ↦ k i.succ
      have hkSplit : r + ∑ i : Fin m, kTail i = n := by
        -- Proof comment: split the total histogram count into the head coordinate and the tail
        -- coordinates on `Fin m`.
        simpa [r, kTail, Fin.sum_univ_succ] using hk
      have hkCons : k = Fin.cons r kTail := by
        -- Proof comment: every histogram on `Fin (m + 1)` is exactly its head count together
        -- with the tail histogram on `Fin m`.
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          rfl
      by_cases htail : n - r = 0
      · have hr : r = n := by
          omega
        have hsum_tail : ∑ i : Fin m, kTail i = 0 := by
          omega
        have hkTailZero : kTail = fun _ : Fin m ↦ 0 := by
          funext i
          have hle : kTail i ≤ ∑ j : Fin m, kTail j := by
            simpa using
              (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (by simp : i ∈ Finset.univ))
          rw [hsum_tail] at hle
          exact Nat.eq_zero_of_le_zero hle
        have hkDeg : k = Fin.cons n (fun _ : Fin m ↦ 0) := by
          calc
            k = Fin.cons r kTail := hkCons
            _ = Fin.cons n (fun _ : Fin m ↦ 0) := by simp [hr, hkTailZero]
        have hmass_one :
            (Nat.multinomial Finset.univ k : ENNReal) *
                ∏ i : Fin (m + 1), (((k i : ℕ) : ENNReal) / (n : ENNReal)) ^ k i
              = 1 := by
          -- Proof comment: when the whole count sits in the head coordinate, the multinomial
          -- coefficient and every tail factor are trivial, so the exact mass is `1`.
          rw [hkDeg]
          have hheadMult :
              Nat.multinomial Finset.univ (Fin.cons n (fun _ : Fin m ↦ 0)) = 1 := by
            have hspec :
                Nat.factorial n =
                  Nat.factorial n *
                    Nat.multinomial Finset.univ (Fin.cons n (fun _ : Fin m ↦ 0)) := by
              simpa [Fin.sum_univ_succ, Fin.prod_univ_succ] using
                (Nat.multinomial_spec (s := Finset.univ)
                  (f := Fin.cons n (fun _ : Fin m ↦ 0))).symm
            have hspec' :
                Nat.factorial n * 1 =
                  Nat.factorial n *
                    Nat.multinomial Finset.univ (Fin.cons n (fun _ : Fin m ↦ 0)) := by
              simpa using hspec
            exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) hspec').symm
          have hratio : ((n : ENNReal) / (n : ENNReal)) ^ n = 1 := by
            by_cases hn0 : n = 0
            · simp [hn0]
            · rw [ENNReal.div_self (by exact_mod_cast hn0) (ENNReal.natCast_ne_top n), one_pow]
          simp [Fin.prod_univ_succ, hheadMult, hratio]
        have hpref_le_one :
            empiricalLowerPrefactor (Fin (m + 1)) n ≤ 1 := by
          -- Proof comment: the prefactor decreases with `n`, so it is bounded by its value `1`
          -- at sample size `0`.
          calc
            empiricalLowerPrefactor (Fin (m + 1)) n
              ≤ empiricalLowerPrefactor (Fin (m + 1)) 0 :=
                empiricalLowerPrefactor_antitone (m + 1) 0 n (Nat.zero_le _)
            _ = 1 := by simp [empiricalLowerPrefactor]
        rwa [hmass_one]
      · have hn : n ≠ 0 := by
          intro hn0
          exact htail (by simp [hn0, r])
        have hr : r ≤ n := by
          omega
        have hsum_tail : ∑ i : Fin m, kTail i = n - r := by
          omega
        have htailLower :
            empiricalLowerPrefactor (Fin m) (n - r) ≤
              (Nat.multinomial Finset.univ kTail : ENNReal) *
                ∏ i : Fin m, (((kTail i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ kTail i :=
          multinomial_selfMass_ge_lowerPrefactor kTail hsum_tail
        have hsplit :
            (Nat.multinomial Finset.univ k : ENNReal) *
                ∏ i : Fin (m + 1), (((k i : ℕ) : ENNReal) / (n : ENNReal)) ^ k i
              =
            binomialSelfMass n r r *
              ((Nat.multinomial Finset.univ kTail : ENNReal) *
                ∏ i : Fin m, (((kTail i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ kTail i) := by
          simpa [hkCons] using
            encodedSelfHistogramMassFinSuccFactor (m := m) (n := n) (r := r) kTail hkSplit htail
        -- Proof comment: the head factor contributes at least `(n + 1)⁻¹`, while the recursive
        -- tail mass contributes at least the lower prefactor at size `n - r`, which dominates the
        -- tail prefactor at size `n`.
        calc
          empiricalLowerPrefactor (Fin (m + 1)) n
            = ((n + 1 : ℕ) : ENNReal)⁻¹ * empiricalLowerPrefactor (Fin m) n := by
                rw [empiricalLowerPrefactor_finSucc]
          _ ≤ ((n + 1 : ℕ) : ENNReal)⁻¹ * empiricalLowerPrefactor (Fin m) (n - r) := by
                exact mul_le_mul_left' (empiricalLowerPrefactor_antitone m (n - r) n (Nat.sub_le _ _)) _
          _ ≤ binomialSelfMass n r r * empiricalLowerPrefactor (Fin m) (n - r) := by
                exact mul_le_mul_right' (binomialSelfMass_ge_inv_succ hn hr) _
          _ ≤ binomialSelfMass n r r *
                ((Nat.multinomial Finset.univ kTail : ENNReal) *
                  ∏ i : Fin m, (((kTail i : ℕ) : ENNReal) / ((n - r : ℕ) : ENNReal)) ^ kTail i) := by
                exact mul_le_mul_left' htailLower _
          _ = (Nat.multinomial Finset.univ k : ENNReal) *
                ∏ i : Fin (m + 1), (((k i : ℕ) : ENNReal) / (n : ENNReal)) ^ k i := by
                rw [hsplit]

end ProbabilityTheory
