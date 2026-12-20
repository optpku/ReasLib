/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.Multinomial
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-!
# Support bounds for multinomial profiles

For fixed positive length or total degree, the number of words or exponent
profiles on `Fin n` with support of size at most `r` is bounded by a constant
times `n^r`. Profiles of degree `2k` with no exponent equal to one have support
of size at most `k`. At equality, every exponent on the support is two, and
the multinomial coefficient is `(2k)! / 2^k`.

The module also bounds any multinomial coefficient by the factorial of its
total degree.
-/

public section

open scoped BigOperators

namespace Fin

/-- For a fixed finite support set `s`, the number of tuple words
whose image is contained in `s` is exactly `s.card ^ m`. -/
private theorem tupleWordsMapsTo_card {m n : ℕ} (s : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin m → Fin n)).filter fun u => ∀ j : Fin m, u j ∈ s).card =
      s.card ^ m) := by
  classical
  have hfilter :
      ((Finset.univ : Finset (Fin m → Fin n)).filter fun u => ∀ j : Fin m, u j ∈ s) =
        Fintype.piFinset (fun _ : Fin m ↦ s) := by
    ext u
    simp
  rw [hfilter]
  simpa using (Fintype.card_piFinset_const s m)

/-- Tuple words with multiplicity support of size at most `r` are
bounded by a fixed constant times `n ^ r`. -/
theorem card_words_support_le_bound {m r : ℕ} (hm : 0 < m) :
    ∃ C : ℕ,
      ∀ n,
        (((Finset.univ : Finset (Fin m → Fin n)).filter
            fun u =>
              (Finset.univ.filter fun i : Fin n ↦ wordHistogram u i ≠ 0).card ≤ r).card ≤
          C * n ^ r) := by
  classical
  let C : ℕ := ∑ t ∈ Finset.Icc 1 r, t ^ m
  refine ⟨C, ?_⟩
  intro n
  cases n with
  | zero =>
      have hfilter_le :
          (((Finset.univ : Finset (Fin m → Fin 0)).filter
              fun u =>
                (Finset.univ.filter fun i : Fin 0 ↦ wordHistogram u i ≠ 0).card ≤ r).card) ≤ 0 := by
        calc
          (((Finset.univ : Finset (Fin m → Fin 0)).filter
              fun u =>
                (Finset.univ.filter fun i : Fin 0 ↦ wordHistogram u i ≠ 0).card ≤ r).card)
              ≤ (Finset.univ : Finset (Fin m → Fin 0)).card := by
                exact Finset.card_filter_le
                  (s := (Finset.univ : Finset (Fin m → Fin 0)))
                  (p := fun u =>
                    (Finset.univ.filter fun i : Fin 0 ↦ wordHistogram u i ≠ 0).card ≤ r)
          _ = 0 := by
              simp [hm.ne']
      exact le_trans hfilter_le (by simp [C])
  | succ n =>
      let A : Finset (Fin m → Fin (n + 1)) :=
        (Finset.univ : Finset (Fin m → Fin (n + 1))).filter
          fun u =>
            (Finset.univ.filter fun i : Fin (n + 1) ↦ wordHistogram u i ≠ 0).card ≤ r
      let B : Finset (Fin m → Fin (n + 1)) :=
        (Finset.Icc 1 r).biUnion fun t =>
          (((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
            ((Finset.univ : Finset (Fin m → Fin (n + 1))).filter fun u ↦ ∀ j : Fin m, u j ∈ s))
      have hsub : A ⊆ B := by
        intro u hu
        let s : Finset (Fin (n + 1)) :=
          Finset.univ.filter fun i : Fin (n + 1) ↦ wordHistogram u i ≠ 0
        have hs_le_r : s.card ≤ r := by
          simpa [A, s] using (Finset.mem_filter.mp hu).2
        have hs_nonempty : s.Nonempty := by
          let j : Fin m := ⟨0, hm⟩
          refine ⟨u j, ?_⟩
          have hpos : 0 < wordHistogram u (u j) := by
            rw [wordHistogram, multinomialCount]
            exact Finset.card_pos.mpr ⟨j, by simp [j]⟩
          simp [s, Nat.ne_of_gt hpos]
        have hs_mem_Icc : s.card ∈ Finset.Icc 1 r := by
          rw [Finset.mem_Icc]
          exact ⟨Finset.one_le_card.mpr hs_nonempty, hs_le_r⟩
        have hs_mem_powerset :
            s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard s.card := by
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, rfl⟩
        have hmaps : ∀ j : Fin m, u j ∈ s := by
          intro j
          have hpos : 0 < wordHistogram u (u j) := by
            rw [wordHistogram, multinomialCount]
            exact Finset.card_pos.mpr ⟨j, by simp⟩
          simp [s, Nat.ne_of_gt hpos]
        -- Proof comment: each admissible word belongs to the support-indexed block determined by
        -- its exact multiplicity support, and `m > 0` rules out the empty-support branch.
        exact Finset.mem_biUnion.2 ⟨s.card, hs_mem_Icc, Finset.mem_biUnion.2 ⟨s, hs_mem_powerset, by
          simp [hmaps]⟩⟩
      have hinner :
          ∀ t ∈ Finset.Icc 1 r,
            ((((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
                ((Finset.univ : Finset (Fin m → Fin (n + 1))).filter fun u ↦
                  ∀ j : Fin m, u j ∈ s)).card) ≤
              ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * t ^ m := by
        intro t ht
        refine Finset.card_biUnion_le_card_mul
          ((Finset.univ : Finset (Fin (n + 1))).powersetCard t)
          (fun s ↦ ((Finset.univ : Finset (Fin m → Fin (n + 1))).filter fun u ↦ ∀ j : Fin m, u j ∈ s))
          (t ^ m) ?_
        intro s hs
        rw [tupleWordsMapsTo_card]
        rw [(Finset.mem_powersetCard.mp hs).2]
      have hsum_le :
          B.card ≤ ∑ t ∈ Finset.Icc 1 r,
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * t ^ m := by
        calc
          B.card ≤ ∑ t ∈ Finset.Icc 1 r,
              ((((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
                  ((Finset.univ : Finset (Fin m → Fin (n + 1))).filter fun u ↦
                    ∀ j : Fin m, u j ∈ s)).card) := by
                simpa [B] using (Finset.card_biUnion_le :
                  ((Finset.Icc 1 r).biUnion fun t =>
                    (((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
                      ((Finset.univ : Finset (Fin m → Fin (n + 1))).filter fun u ↦
                        ∀ j : Fin m, u j ∈ s))).card ≤
                    ∑ t ∈ Finset.Icc 1 r,
                      ((((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
                          ((Finset.univ : Finset (Fin m → Fin (n + 1))).filter fun u ↦
                            ∀ j : Fin m, u j ∈ s)).card))
          _ ≤ ∑ t ∈ Finset.Icc 1 r,
              ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * t ^ m := by
                refine Finset.sum_le_sum ?_
                intro t ht
                exact hinner t ht
      have hterm :
          ∀ t ∈ Finset.Icc 1 r,
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * t ^ m ≤
              t ^ m * (n + 1) ^ r := by
        intro t ht
        have ht_le_r : t ≤ r := (Finset.mem_Icc.mp ht).2
        have hchoose :
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card ≤ (n + 1) ^ t := by
          rw [Finset.card_powersetCard]
          simpa using (Nat.choose_le_pow (n + 1) t)
        have hpow : (n + 1) ^ t ≤ (n + 1) ^ r := by
          exact Nat.pow_le_pow_right (Nat.succ_pos _) ht_le_r
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_right (t ^ m) (hchoose.trans hpow)
      -- Proof comment: after covering by support size, the support is chosen in at most `n ^ t`
      -- ways and each chosen support carries exactly `t ^ m` tuple words.
      calc
        A.card ≤ B.card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ Finset.Icc 1 r,
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * t ^ m := hsum_le
        _ ≤ ∑ t ∈ Finset.Icc 1 r, t ^ m * (n + 1) ^ r := by
              refine Finset.sum_le_sum ?_
              intro t ht
              exact hterm t ht
        _ = C * (n + 1) ^ r := by
              simp [C, Finset.sum_mul]

/-- If every nonzero exponent in a profile is at least `2`, then the
support size is at most half of the total degree. -/
theorem two_mul_card_nonzero_profile_le
    {m n : ℕ} (a : Fin n → ℕ)
    (hsum : ∑ i : Fin n, a i = m)
    (h_no_one : ∀ i : Fin n, a i ≠ 1) :
    2 * (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ m := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
  have hs_le_sum : 2 * s.card ≤ Finset.sum s a := by
    -- Proof comment: every exponent on the support is at least `2` because the only smaller
    -- nonnegative possibilities are `0` and `1`, both excluded.
    calc
      2 * s.card = Finset.sum s (fun _ : Fin n ↦ 2) := by
        simp [two_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ Finset.sum s a := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hi0 : a i ≠ 0 := by
          simpa [s] using (Finset.mem_filter.mp hi).2
        have hpos : 0 < a i := Nat.pos_of_ne_zero hi0
        have hne1 : a i ≠ 1 := h_no_one i
        omega
  have hs_sum : Finset.sum s a = ∑ i : Fin n, a i := by
    -- Proof comment: outside the support the profile coordinates vanish, so the restricted and
    -- unrestricted sums agree.
    rw [show s = Finset.univ.filter fun i : Fin n ↦ a i ≠ 0 by rfl]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hi0 : a i = 0
    · simp [hi0]
    · simp [hi0]
  calc
    2 * (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card = 2 * s.card := by
      rfl
    _ ≤ Finset.sum s a := hs_le_sum
    _ = ∑ i : Fin n, a i := hs_sum
    _ = m := hsum

/-- The pure pair profile attached to `s` places exponent `2` on `s`
and `0` elsewhere. -/
@[expose] def pairProfile {n : ℕ} (s : Finset (Fin n)) : Fin n → ℕ :=
  fun i ↦ if i ∈ s then 2 else 0

/-- The multinomial coefficient of a pure pair profile is
`(2k)! / 2^k`. -/
theorem multinomial_pairProfile
    {k n : ℕ} {s : Finset (Fin n)}
    (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
    (Nat.multinomial (Finset.univ : Finset (Fin n)) (pairProfile s) : ℝ) =
      (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k) := by
  have hsum_pair : ∑ i : Fin n, pairProfile s i = 2 * k := by
    -- Proof comment: the pair profile contributes `2` on the chosen support and `0` elsewhere.
    calc
      ∑ i : Fin n, pairProfile s i = ∑ i : Fin n, if i ∈ s then 2 else 0 := by
        rfl
      _ = Finset.sum s (fun _ : Fin n ↦ (2 : ℕ)) := by
            simpa using (Finset.sum_ite_mem (s := s) (f := fun _ : Fin n ↦ (2 : ℕ)))
      _ = 2 * k := by
            simpa [Nat.mul_comm, (Finset.mem_powersetCard.mp hs).2]
  have hprod_factorial : ∏ i : Fin n, Nat.factorial (pairProfile s i) = 2 ^ k := by
    -- Proof comment: on the support we get the constant factor `2! = 2`, and off the support we
    -- get `0! = 1`.
    have hconst_prod :
        Finset.prod s (fun _ : Fin n ↦ Nat.factorial 2) = Nat.factorial 2 ^ s.card :=
      by simpa using (Finset.prod_const (s := s) (b := Nat.factorial 2))
    calc
      ∏ i : Fin n, Nat.factorial (pairProfile s i)
          = ∏ i : Fin n, if i ∈ s then Nat.factorial 2 else 1 := by
              refine Finset.prod_congr rfl ?_
              intro i hi
              by_cases hi_mem : i ∈ s
              · simp [pairProfile, hi_mem]
              · simp [pairProfile, hi_mem]
      _ = Finset.prod s (fun _ : Fin n ↦ Nat.factorial 2) := by
            simpa using (Finset.prod_ite_mem (s := s) (f := fun _ : Fin n ↦ Nat.factorial 2))
      _ = Nat.factorial 2 ^ s.card := hconst_prod
      _ = 2 ^ k := by
            rw [(Finset.mem_powersetCard.mp hs).2]
            norm_num
  have hnat :
      Nat.multinomial (Finset.univ : Finset (Fin n)) (pairProfile s) * 2 ^ k =
        Nat.factorial (2 * k) := by
    simpa [hsum_pair, hprod_factorial, Nat.mul_comm] using
      (Nat.multinomial_spec (s := (Finset.univ : Finset (Fin n))) (f := pairProfile s))
  have hpow_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  have hcast :
      (Nat.multinomial (Finset.univ : Finset (Fin n)) (pairProfile s) : ℝ) * ((2 : ℝ) ^ k) =
        (Nat.factorial (2 * k) : ℝ) := by
    exact_mod_cast hnat
  apply (eq_div_iff hpow_ne).2
  exact hcast

/-- In odd total degree, any profile without exponent `1` has support
cardinality at most `k - 1`. -/
private theorem card_nonzero_profile_le_odd
    {k n : ℕ} (a : Fin n → ℕ)
    (hsum : ∑ i : Fin n, a i = 2 * k - 1)
    (h_no_one : ∀ i : Fin n, a i ≠ 1) :
    (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ k - 1 := by
  have hhalf :=
    two_mul_card_nonzero_profile_le (m := 2 * k - 1) a hsum h_no_one
  -- Proof comment: compare `2 * |support| ≤ 2k - 1` with the next even number `2k`.
  omega

/-- A profile of total degree `2k` with support size `k` and no exponent `1`
has every nonzero exponent equal to `2`. -/
private theorem nonzero_profile_eq_two_of_even_sum_support_eq
    {k n : ℕ} (a : Fin n → ℕ)
    (hsum : ∑ i : Fin n, a i = 2 * k)
    (h_no_one : ∀ i : Fin n, a i ≠ 1)
    (hsupp : (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card = k) :
    ∀ i : Fin n, a i ≠ 0 → a i = 2 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
  have hs_sum : Finset.sum s a = 2 * k := by
    -- Proof comment: the profile sum lives entirely on the nonzero support.
    calc
      Finset.sum s a = ∑ i : Fin n, a i := by
        rw [show s = Finset.univ.filter fun i : Fin n ↦ a i ≠ 0 by rfl]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hi0 : a i = 0
        · simp [hi0]
        · simp [hi0]
      _ = 2 * k := hsum
  intro i hi_nonzero
  have hi_mem : i ∈ s := by
    simp [s, hi_nonzero]
  have hrest_ge : 2 * (s.erase i).card ≤ Finset.sum (s.erase i) a := by
    -- Proof comment: all remaining support entries are still at least `2`.
    calc
      2 * (s.erase i).card = Finset.sum (s.erase i) (fun _ : Fin n ↦ 2) := by
        simp [two_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ Finset.sum (s.erase i) a := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
        have hj0 : a j ≠ 0 := by
          simpa [s] using (Finset.mem_filter.mp hj_mem).2
        have hj1 : a j ≠ 1 := h_no_one j
        omega
  have hs_erase : (s.erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem hi_mem, hsupp]
  have hs_decomp : Finset.sum s a = a i + Finset.sum (s.erase i) a := by
    simpa [add_comm] using (s.sum_erase_add a hi_mem).symm
  have hai_le_two : a i ≤ 2 := by
    have : a i + 2 * (k - 1) ≤ 2 * k := by
      calc
        a i + 2 * (k - 1) = a i + 2 * (s.erase i).card := by rw [hs_erase]
        _ ≤ a i + Finset.sum (s.erase i) a := Nat.add_le_add_left hrest_ge _
        _ = Finset.sum s a := hs_decomp.symm
        _ = 2 * k := hs_sum
    omega
  have hi1 : a i ≠ 1 := h_no_one i
  omega

/-- A profile of total degree `2k` with no exponent `1` and an exponent greater than `2`
has support size at most `k - 1`. -/
private theorem card_nonzero_profile_le_even_of_not_all_two
    {k n : ℕ} (a : Fin n → ℕ)
    (hsum : ∑ i : Fin n, a i = 2 * k)
    (h_no_one : ∀ i : Fin n, a i ≠ 1)
    (h_not_all_two : ∃ i : Fin n, a i ≠ 0 ∧ a i ≠ 2) :
    (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ k - 1 := by
  have hhalf := two_mul_card_nonzero_profile_le (m := 2 * k) a hsum h_no_one
  have hsupp_le :
      (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ k := by
    omega
  by_cases hsupp :
      (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card = k
  · obtain ⟨i, hi0, hi2⟩ := h_not_all_two
    have hall_two := nonzero_profile_eq_two_of_even_sum_support_eq a hsum h_no_one hsupp i hi0
    exact (hi2 hall_two).elim
  · omega

/-- An even profile with no exponent `1` and maximal support is the
pure pair profile of its support. -/
theorem profile_eq_pairProfile_of_even_sum_support_eq
    {k n : ℕ} (a : Fin n → ℕ)
    (ha : a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) (2 * k))
    (h_no_one : ∀ i : Fin n, a i ≠ 1)
    (hsupp : (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card = k) :
    let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
    s ∈ (Finset.univ : Finset (Fin n)).powersetCard k ∧ a = pairProfile s := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
  change s ∈ (Finset.univ : Finset (Fin n)).powersetCard k ∧ a = pairProfile s
  have hsum : ∑ i : Fin n, a i = 2 * k := (Finset.mem_piAntidiag.mp ha).1
  refine ⟨?_, ?_⟩
  · -- Proof comment: the support is by construction a `k`-subset of `Fin n`.
    simp [s, hsupp]
  · -- Proof comment: on the support every exponent is `2`, and off the support every exponent is
    -- `0`, so the profile is exactly the pure pair profile of its support.
    ext i
    by_cases hi : i ∈ s
    · have hi0 : a i ≠ 0 := by
        simpa [s] using (Finset.mem_filter.mp hi).2
      have htwo := nonzero_profile_eq_two_of_even_sum_support_eq a hsum h_no_one hsupp i hi0
      simp [pairProfile, hi, htwo]
    · have hi0 : a i = 0 := by
        by_contra hne
        exact hi (by simp [s, hne])
      simp [pairProfile, hi, hi0]

/-- A `k`-subset of `Fin n` yields a maximal-support pure pair
profile in the even moment expansion, and its support is exactly that subset. -/
theorem pairProfile_mem_evenPairBlock
    {k n : ℕ} {s : Finset (Fin n)}
    (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
    pairProfile s ∈
        ((Finset.piAntidiag (Finset.univ : Finset (Fin n)) (2 * k)).filter
          (fun a ↦ ¬ ∃ i : Fin n, a i = 1)).filter
          (fun a ↦ (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card = k) ∧
      (Finset.univ.filter fun i : Fin n ↦ pairProfile s i ≠ 0) = s := by
  classical
  have hsupport :
      (Finset.univ.filter fun i : Fin n ↦ pairProfile s i ≠ 0) = s := by
    -- Proof comment: the pair profile is nonzero exactly on the chosen support `s`.
    ext i
    by_cases hi : i ∈ s
    · simp [pairProfile, hi]
    · simp [pairProfile, hi]
  have hsum_pair : ∑ i : Fin n, pairProfile s i = 2 * k := by
    -- Proof comment: the pair profile contributes `2` on `s` and `0` outside `s`.
    calc
      ∑ i : Fin n, pairProfile s i = ∑ i : Fin n, if i ∈ s then 2 else 0 := by
        rfl
      _ = Finset.sum s (fun _ : Fin n ↦ (2 : ℕ)) := by
            simpa using (Finset.sum_ite_mem (s := s) (f := fun _ : Fin n ↦ (2 : ℕ)))
      _ = 2 * k := by
            simpa [Nat.mul_comm, (Finset.mem_powersetCard.mp hs).2]
  refine ⟨?_, hsupport⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_piAntidiag.mpr ⟨hsum_pair, ?_⟩
      intro i hi
      simp
    · -- Proof comment: a pure pair profile only takes the values `0` and `2`, never `1`.
      intro hOne
      rcases hOne with ⟨i, hi⟩
      by_cases hi_mem : i ∈ s
      · simp [pairProfile, hi_mem] at hi
      · simp [pairProfile, hi_mem] at hi
  · -- Proof comment: the support cardinality is exactly `k` because the support is `s`.
    simpa [hsupport] using (Finset.mem_powersetCard.mp hs).2

/-- A profile of total degree `2k` has an exponent `1`, is the pair profile of a
`k`-element support, or has support size at most `k - 1`. -/
theorem evenProfileTrichotomy
    {k n : ℕ} (a : Fin n → ℕ)
    (ha : a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) (2 * k)) :
    (∃ i : Fin n, a i = 1) ∨
      ((let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
        s ∈ (Finset.univ : Finset (Fin n)).powersetCard k ∧ a = pairProfile s)) ∨
      (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ k - 1 := by
  classical
  by_cases hOne : ∃ i : Fin n, a i = 1
  · exact Or.inl hOne
  · have h_no_one : ∀ i : Fin n, a i ≠ 1 := by
      intro i hi
      exact hOne ⟨i, hi⟩
    by_cases hsupp : (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card = k
    · -- Proof comment: the maximal-support non-singleton case is exactly the pure pair profile.
      exact Or.inr <| Or.inl <|
        profile_eq_pairProfile_of_even_sum_support_eq a ha h_no_one hsupp
    · have hsum : ∑ i : Fin n, a i = 2 * k := (Finset.mem_piAntidiag.mp ha).1
      have hhalf := two_mul_card_nonzero_profile_le a hsum h_no_one
      have hsupp_le :
          (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ k := by
        omega
      -- Proof comment: outside the maximal-support case, the even half-support bound forces one
      -- fewer active coordinate.
      exact Or.inr <| Or.inr <| by
        omega

/-- The support of a profile on `Fin n` has cardinality at most its
total degree. -/
theorem card_nonzero_profile_le
    {m n : ℕ} (a : Fin n → ℕ)
    (hsum : ∑ i : Fin n, a i = m) :
    (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ m := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≠ 0
  have hs_le_sum : s.card ≤ Finset.sum s a := by
    -- Proof comment: every profile coordinate on the support is at least `1`.
    calc
      s.card = Finset.sum s (fun _ : Fin n ↦ 1) := by simp
      _ ≤ Finset.sum s a := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hi0 : a i ≠ 0 := by
          simpa [s] using (Finset.mem_filter.mp hi).2
        exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi0)
  have hs_sum : Finset.sum s a = ∑ i : Fin n, a i := by
    -- Proof comment: outside the support all profile entries vanish, so the restriction is exact.
    rw [show s = Finset.univ.filter fun i : Fin n ↦ a i ≠ 0 by rfl]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hi0 : a i = 0
    · simp [hi0]
    · simp [hi0]
  calc
    (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card = s.card := by
      rfl
    _ ≤ Finset.sum s a := hs_le_sum
    _ = ∑ i : Fin n, a i := hs_sum
    _ = m := hsum

/-- The number of degree-`m` profiles on `Fin n` with support of size
at most `r` is bounded by a fixed constant times `n ^ r`. -/
theorem card_piAntidiag_support_le_bound {m r : ℕ} (hm : 0 < m) :
    ∃ C : ℕ,
      ∀ n,
        (((Finset.piAntidiag (Finset.univ : Finset (Fin n)) m).filter
            fun a =>
              (Finset.univ.filter fun i : Fin n ↦ a i ≠ 0).card ≤ r).card ≤
          C * n ^ r) := by
  classical
  -- Route correction: count profiles by first choosing their support and then restricting the
  -- profile to that support as a function into `Fin (m + 1)`.
  let C : ℕ := ∑ t ∈ Finset.Icc 1 r, (m + 1) ^ t
  refine ⟨C, ?_⟩
  intro n
  cases n with
  | zero =>
      have hcard0 :
          (((Finset.piAntidiag (Finset.univ : Finset (Fin 0)) m).filter
              fun a =>
                (Finset.univ.filter fun i : Fin 0 ↦ a i ≠ 0).card ≤ r).card) = 0 := by
        simp [hm.ne']
      rw [hcard0]
      exact Nat.zero_le _
  | succ n =>
      let A : Finset (Fin (n + 1) → ℕ) :=
        (Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) m).filter
          fun a =>
            (Finset.univ.filter fun i : Fin (n + 1) ↦ a i ≠ 0).card ≤ r
      let block (s : Finset (Fin (n + 1))) : Finset (Fin (n + 1) → ℕ) :=
        (Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) m).filter
          fun a ↦ ∀ i : Fin (n + 1), a i ≠ 0 → i ∈ s
      let B : Finset (Fin (n + 1) → ℕ) :=
        (Finset.Icc 1 r).biUnion fun t =>
          (((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s => block s)
      have hsub : A ⊆ B := by
        intro a ha
        let s : Finset (Fin (n + 1)) := Finset.univ.filter fun i : Fin (n + 1) ↦ a i ≠ 0
        have ha_pi : a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) m :=
          (Finset.mem_filter.mp ha).1
        have hs_le_r : s.card ≤ r := by
          simpa [A, s] using (Finset.mem_filter.mp ha).2
        have hs_nonempty : s.Nonempty := by
          by_contra hs_empty
          have hs_zero : ∀ i : Fin (n + 1), a i = 0 := by
            intro i
            by_contra hi
            exact hs_empty ⟨i, by simp [s, hi]⟩
          have hsum : ∑ i : Fin (n + 1), a i = m := (Finset.mem_piAntidiag.mp ha_pi).1
          have hm_zero : m = 0 := by
            calc
              m = ∑ i : Fin (n + 1), a i := hsum.symm
              _ = 0 := by simp [hs_zero]
          exact hm.ne' hm_zero
        have hs_mem_Icc : s.card ∈ Finset.Icc 1 r := by
          rw [Finset.mem_Icc]
          exact ⟨Finset.one_le_card.mpr hs_nonempty, hs_le_r⟩
        have hs_mem_powerset :
            s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard s.card := by
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, rfl⟩
        have ha_block : a ∈ block s := by
          refine Finset.mem_filter.mpr ⟨ha_pi, ?_⟩
          intro i hi
          simp [s, hi]
        exact Finset.mem_biUnion.2 ⟨s.card, hs_mem_Icc, Finset.mem_biUnion.2 ⟨s, hs_mem_powerset, ha_block⟩⟩
      have hblock_card :
          ∀ t ∈ Finset.Icc 1 r,
            ∀ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard t,
              (block s).card ≤ (m + 1) ^ t := by
        intro t ht s hs
        let F : (Fin (n + 1) → ℕ) → s → Fin (m + 1) := fun a i ↦
          ⟨min (a i.1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        have hle_m :
            ∀ a ∈ block s, ∀ i : s, a i.1 ≤ m := by
          intro a ha i
          have hsum : ∑ j : Fin (n + 1), a j = m := (Finset.mem_piAntidiag.mp ((Finset.mem_filter.mp ha).1)).1
          calc
            a i.1 ≤ ∑ j : Fin (n + 1), a j := by
              simpa using
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (by simp : i.1 ∈ (Finset.univ : Finset (Fin (n + 1)))))
            _ = m := hsum
        have hF_maps : Set.MapsTo F (block s) (Finset.univ : Finset (s → Fin (m + 1))) := by
          intro a ha
          simp [F]
        have hF_inj : Set.InjOn F (block s) := by
          intro a ha b hb hab
          ext i
          by_cases hi : i ∈ s
          · have hai_le : a i ≤ m := hle_m a ha ⟨i, hi⟩
            have hbi_le : b i ≤ m := hle_m b hb ⟨i, hi⟩
            have hval :
                min (a i) m = min (b i) m := by
              exact congrArg Fin.val (congr_fun hab ⟨i, hi⟩)
            simpa [F, Nat.min_eq_left hai_le, Nat.min_eq_left hbi_le] using hval
          · have ha_support : ∀ j : Fin (n + 1), a j ≠ 0 → j ∈ s := (Finset.mem_filter.mp ha).2
            have hb_support : ∀ j : Fin (n + 1), b j ≠ 0 → j ∈ s := (Finset.mem_filter.mp hb).2
            have hai0 : a i = 0 := by
              by_contra hai
              exact hi (ha_support i hai)
            have hbi0 : b i = 0 := by
              by_contra hbi
              exact hi (hb_support i hbi)
            simp [hai0, hbi0]
        calc
          (block s).card ≤ (Finset.univ : Finset (s → Fin (m + 1))).card :=
            Finset.card_le_card_of_injOn F hF_maps hF_inj
          _ = (m + 1) ^ s.card := by simp
          _ = (m + 1) ^ t := by rw [(Finset.mem_powersetCard.mp hs).2]
      have hinner :
          ∀ t ∈ Finset.Icc 1 r,
            ((((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
                block s).card) ≤
              ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * (m + 1) ^ t := by
        intro t ht
        refine Finset.card_biUnion_le_card_mul
          ((Finset.univ : Finset (Fin (n + 1))).powersetCard t)
          (fun s ↦ block s)
          ((m + 1) ^ t) ?_
        intro s hs
        exact hblock_card t ht s hs
      have hsum_le :
          B.card ≤ ∑ t ∈ Finset.Icc 1 r,
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * (m + 1) ^ t := by
        calc
          B.card ≤ ∑ t ∈ Finset.Icc 1 r,
              ((((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
                  block s).card) := by
                simpa [B] using (Finset.card_biUnion_le :
                  ((Finset.Icc 1 r).biUnion fun t =>
                    (((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
                      block s)).card ≤
                    ∑ t ∈ Finset.Icc 1 r,
                      ((((Finset.univ : Finset (Fin (n + 1))).powersetCard t).biUnion fun s =>
                          block s).card))
          _ ≤ ∑ t ∈ Finset.Icc 1 r,
              ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * (m + 1) ^ t := by
                refine Finset.sum_le_sum ?_
                intro t ht
                exact hinner t ht
      have hterm :
          ∀ t ∈ Finset.Icc 1 r,
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * (m + 1) ^ t ≤
              (m + 1) ^ t * (n + 1) ^ r := by
        intro t ht
        have ht_le_r : t ≤ r := (Finset.mem_Icc.mp ht).2
        have hchoose :
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card ≤ (n + 1) ^ t := by
          rw [Finset.card_powersetCard]
          simpa using (Nat.choose_le_pow (n + 1) t)
        have hpow : (n + 1) ^ t ≤ (n + 1) ^ r := by
          exact Nat.pow_le_pow_right (Nat.succ_pos _) ht_le_r
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_right ((m + 1) ^ t) (hchoose.trans hpow)
      -- Proof comment: cover profiles by their exact support, inject each support block into
      -- functions valued in `Fin (m + 1)`, and then count support choices by binomial bounds.
      calc
        A.card ≤ B.card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ Finset.Icc 1 r,
            ((Finset.univ : Finset (Fin (n + 1))).powersetCard t).card * (m + 1) ^ t := hsum_le
        _ ≤ ∑ t ∈ Finset.Icc 1 r, (m + 1) ^ t * (n + 1) ^ r := by
              refine Finset.sum_le_sum ?_
              intro t ht
              exact hterm t ht
        _ = C * (n + 1) ^ r := by
              simp [C, Finset.sum_mul]

/-- A multinomial coefficient of total degree `m` is at most `m!`. -/
theorem multinomial_le_factorial_of_mem_piAntidiag
    {m n : ℕ} {a : Fin n → ℕ}
    (ha : a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m) :
    Nat.multinomial (Finset.univ : Finset (Fin n)) a ≤ Nat.factorial m := by
  have hsum : ∑ i : Fin n, a i = m := (Finset.mem_piAntidiag.mp ha).1
  have hprod_pos : 0 < ∏ i : Fin n, Nat.factorial (a i) := by
    -- Proof comment: every factorial factor is positive, so the whole denominator product is
    -- positive as well.
    refine Finset.prod_pos ?_
    intro i hi
    exact Nat.factorial_pos _
  -- Proof comment: the multinomial identity writes `m!` as the multinomial coefficient times a
  -- positive product of factorials, so dropping that extra factor only decreases the value.
  calc
    Nat.multinomial (Finset.univ : Finset (Fin n)) a
        ≤ Nat.multinomial (Finset.univ : Finset (Fin n)) a *
            ∏ i : Fin n, Nat.factorial (a i) := by
              exact Nat.le_mul_of_pos_right _ hprod_pos
    _ = Nat.factorial m := by
          simpa [hsum, Nat.mul_comm] using
            (Nat.multinomial_spec (s := (Finset.univ : Finset (Fin n))) (f := a))

end Fin
