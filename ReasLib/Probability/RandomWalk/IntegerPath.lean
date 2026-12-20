/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Positivity

/-!
# Extremal behavior of integer paths

An integer-valued path that visits every integer has extended-real limit
inferior `⊥` and limit superior `⊤`. A nearest-neighbor path that visits each
state only finitely often tends to one of the two ends of the integer line.
The nearest-neighbor condition forces the path to cross zero whenever it
moves between the positive and negative half-lines.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open Filter

namespace ProbabilityTheory

/-- If a deterministic integer-valued path hits every nonnegative level,
then it crosses every integer threshold infinitely often on the positive side. -/
private theorem integerPath_frequently_ge_of_hitsEveryNat
    (Y : ℕ → ℤ) (hpos : ∀ m : ℕ, ∃ n : ℕ, Y n = m) (M : ℤ) :
    ∃ᶠ n in atTop, M ≤ Y n := by
  rw [Nat.frequently_atTop_iff_infinite]
  let offset : ℕ := Int.natAbs M
  let pick : ℕ → ℕ := fun t ↦ Classical.choose (hpos (offset + t))
  have hpick : ∀ t : ℕ, Y (pick t) = ((offset + t : ℕ) : ℤ) := by
    intro t
    exact Classical.choose_spec (hpos (offset + t))
  have hinj : Function.Injective pick := by
    intro a b hab
    have hEq : (((offset + a : ℕ) : ℤ)) = (((offset + b : ℕ) : ℤ)) := by
      rw [← hpick a, hab, hpick b]
    omega
  have hsubset : Set.range pick ⊆ {n : ℕ | M ≤ Y n} := by
    intro n hn
    rcases hn with ⟨t, rfl⟩
    change M ≤ Y (pick t)
    rw [hpick t]
    have hMle : M ≤ ((offset : ℕ) : ℤ) := by
      by_cases hM : 0 ≤ M
      · simpa [offset, Int.ofNat_natAbs_of_nonneg hM] using hM
      · exact le_trans (le_of_not_ge hM) (by simp [offset])
    exact le_trans hMle (by exact_mod_cast Nat.le_add_right offset t)
  exact Set.Infinite.mono hsubset (Set.infinite_range_of_injective hinj)

/-- If a deterministic integer-valued path hits every negative level,
then it crosses every integer threshold infinitely often on the negative side. -/
private theorem integerPath_frequently_le_of_hitsEveryNeg
    (Y : ℕ → ℤ) (hneg : ∀ m : ℕ, ∃ n : ℕ, Y n = -((m : ℤ))) (M : ℤ) :
    ∃ᶠ n in atTop, Y n ≤ M := by
  rw [Nat.frequently_atTop_iff_infinite]
  let offset : ℕ := Int.natAbs M
  let pick : ℕ → ℕ := fun t ↦ Classical.choose (hneg (offset + t))
  have hpick : ∀ t : ℕ, Y (pick t) = -(((offset + t : ℕ) : ℤ)) := by
    intro t
    exact Classical.choose_spec (hneg (offset + t))
  have hinj : Function.Injective pick := by
    intro a b hab
    have hEq : -((((offset + a : ℕ) : ℤ))) = -((((offset + b : ℕ) : ℤ))) := by
      rw [← hpick a, hab, hpick b]
    omega
  have hsubset : Set.range pick ⊆ {n : ℕ | Y n ≤ M} := by
    intro n hn
    rcases hn with ⟨t, rfl⟩
    change Y (pick t) ≤ M
    rw [hpick t]
    have hbase : -(((offset : ℕ) : ℤ)) ≤ M := by
      by_cases hM : 0 ≤ M
      · exact le_trans (by simp [offset]) hM
      · have hMle : M ≤ 0 := le_of_not_ge hM
        simpa [offset, Int.ofNat_natAbs_of_nonpos hMle] using le_rfl
    have hmono : -((((offset + t : ℕ) : ℤ))) ≤ -(((offset : ℕ) : ℤ)) := by
      omega
    exact le_trans hmono hbase
  exact Set.Infinite.mono hsubset (Set.infinite_range_of_injective hinj)

/-- If a deterministic path visits every positive and negative integer,
then its `EReal` liminf and limsup are `⊥` and `⊤`. -/
theorem integerPath_liminf_eq_bot_and_limsup_eq_top_of_hitsEveryInteger
    (Y : ℕ → ℤ)
    (hneg : ∀ m : ℕ, ∃ n : ℕ, Y n = -((m : ℤ)))
    (hpos : ∀ m : ℕ, ∃ n : ℕ, Y n = m) :
    liminf (fun n ↦ (((Y n : ℤ) : ℝ) : EReal)) atTop = ⊥ ∧
      limsup (fun n ↦ (((Y n : ℤ) : ℝ) : EReal)) atTop = ⊤ := by
  constructor
  · -- Proof comment: every real threshold lies above some integer level that the path visits
    -- infinitely often on the negative side, forcing the liminf down to `⊥`.
    rw [EReal.eq_bot_iff_forall_lt]
    intro N
    let M : ℤ := Int.floor N - 1
    have hfreq :
        ∃ᶠ n in atTop,
          ((((Y n : ℤ) : ℝ) : EReal)) ≤ ((((M : ℤ) : ℝ) : EReal)) := by
      refine (integerPath_frequently_le_of_hitsEveryNeg Y hneg M).mono ?_
      intro n hn
      exact_mod_cast hn
    have hM_le :
        liminf (fun n ↦ (((Y n : ℤ) : ℝ) : EReal)) atTop ≤
          ((((M : ℤ) : ℝ) : EReal)) :=
      (liminf_le_iff').2 fun y hy ↦ hfreq.mono fun n hn ↦ le_trans hn hy.le
    have hMN : ((((M : ℤ) : ℝ) : EReal)) < N := by
      have hMN_real : (M : ℝ) < N := by
        have hfloor : (Int.floor N : ℝ) ≤ N := by
          exact_mod_cast Int.floor_le N
        calc
          (M : ℝ) = (Int.floor N : ℝ) - 1 := by
            dsimp [M]
            norm_num
          _ < Int.floor N := by linarith
          _ ≤ N := hfloor
      exact_mod_cast hMN_real
    exact lt_of_le_of_lt hM_le hMN
  · -- Proof comment: every real threshold lies below some integer level that the path visits
    -- infinitely often on the positive side, forcing the limsup up to `⊤`.
    rw [EReal.eq_top_iff_forall_lt]
    intro N
    rcases exists_nat_gt N with ⟨m, hm⟩
    have hfreq :
        ∃ᶠ n in atTop,
          ((((m + 1 : ℕ) : ℝ) : EReal)) ≤ ((((Y n : ℤ) : ℝ) : EReal)) := by
      refine (integerPath_frequently_ge_of_hitsEveryNat Y hpos (m + 1)).mono ?_
      intro n hn
      exact_mod_cast hn
    have hlim :
        ((((m + 1 : ℕ) : ℝ) : EReal)) ≤
          limsup (fun n ↦ (((Y n : ℤ) : ℝ) : EReal)) atTop :=
      le_limsup_of_frequently_le hfreq
    have hm_succ : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self m
    have hN' : N < ((m + 1 : ℕ) : ℝ) := by
      exact lt_trans hm hm_succ
    exact lt_of_lt_of_le (by exact_mod_cast hN') hlim

/-- Once a nearest-neighbor integer path has reached a negative state
after its last visit to `0`, every later step stays on the negative side. -/
private theorem integerPath_neg_of_no_zero_after
    (Y : ℕ → ℤ)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1)
    {N : ℕ} (hN : Y N < 0) (hnozero : ∀ n : ℕ, N ≤ n → Y n ≠ 0) :
    ∀ n : ℕ, N ≤ n → Y n < 0 := by
  intro n hn
  induction' hn with n hn ih
  · -- Proof comment: the sign at the anchor time `N` is already negative.
    simpa using hN
  · have hpred : Y n < 0 := ih
    rcases hstep n with hright | hleft
    · -- Proof comment: a right jump from a negative state lands in `(-∞, 0]`; excluding `0`
      -- forces the new position to remain negative.
      have hnonzero : Y (n + 1) ≠ 0 := hnozero (n + 1) (le_trans hn (Nat.le_succ n))
      have hle : Y (n + 1) ≤ 0 := by
        rw [hright]
        omega
      exact lt_of_le_of_ne hle (by simpa [eq_comm] using hnonzero)
    · -- Proof comment: a left jump preserves negativity outright.
      calc
        Y (n + 1) = Y n - 1 := hleft
        _ < 0 := by omega

/-- Once a nearest-neighbor integer path has reached a positive state
after its last visit to `0`, every later step stays on the positive side. -/
private theorem integerPath_pos_of_no_zero_after
    (Y : ℕ → ℤ)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1)
    {N : ℕ} (hN : 0 < Y N) (hnozero : ∀ n : ℕ, N ≤ n → Y n ≠ 0) :
    ∀ n : ℕ, N ≤ n → 0 < Y n := by
  intro n hn
  induction' hn with n hn ih
  · -- Proof comment: the sign at the anchor time `N` is already positive.
    simpa using hN
  · have hpred : 0 < Y n := ih
    rcases hstep n with hright | hleft
    · -- Proof comment: a right jump from a positive state stays positive.
      calc
        0 < Y n + 1 := by omega
        _ = Y (n + 1) := by omega
    · -- Proof comment: a left jump from a positive state lands in `[0, ∞)`; excluding `0`
      -- keeps it strictly positive.
      have hnonzero : Y (n + 1) ≠ 0 := hnozero (n + 1) (le_trans hn (Nat.le_succ n))
      have hge : 0 ≤ Y (n + 1) := by
        rw [hleft]
        omega
      exact lt_of_le_of_ne hge (by simpa using hnonzero.symm)

/-- If each state of an integer-valued path is visited only finitely
often, then the set of times spent in any fixed positive band is finite. -/
private theorem integerPath_smallPositiveValues_finite
    (Y : ℕ → ℤ) (hfinite : ∀ z : ℤ, Set.Finite {n : ℕ | Y n = z}) (b : ℤ) :
    Set.Finite {n : ℕ | 0 < Y n ∧ Y n < b} := by
  classical
  by_cases hb : b ≤ 1
  · have hsubset : {n : ℕ | 0 < Y n ∧ Y n < b} ⊆ (∅ : Set ℕ) := by
      intro n hn
      rcases hn with ⟨hpos, hlt⟩
      have : False := by omega
      simpa using this
    -- Proof comment: when `b ≤ 1`, there are no positive integers strictly below `b`.
    exact Set.Finite.subset (by simpa using (Set.finite_empty : (∅ : Set ℕ).Finite)) hsubset
  · let s : Finset ℤ := Finset.Icc 1 (b - 1)
    have hs : {n : ℕ | 0 < Y n ∧ Y n < b} ⊆ ⋃ z ∈ s, {n : ℕ | Y n = z} := by
      intro n hn
      rcases hn with ⟨hpos, hlt⟩
      have h1 : (1 : ℤ) ≤ Y n := by omega
      have h2 : Y n ≤ b - 1 := by omega
      have hyn : Y n ∈ s := by
        simp [s, h1, h2]
      exact Set.mem_iUnion.2 ⟨Y n, Set.mem_iUnion.2 ⟨hyn, by simp⟩⟩
    -- Proof comment: only the finitely many states in `{1, ..., b - 1}` can occur in this band.
    refine Set.Finite.subset ?_ hs
    refine (s.finite_toSet).biUnion ?_
    intro z hz
    simpa using hfinite z

/-- If each state of an integer-valued path is visited only finitely
often, then the set of times spent in any fixed negative band is finite. -/
private theorem integerPath_negativeBand_finite
    (Y : ℕ → ℤ) (hfinite : ∀ z : ℤ, Set.Finite {n : ℕ | Y n = z}) (b : ℤ) :
    Set.Finite {n : ℕ | b < Y n ∧ Y n < 0} := by
  classical
  by_cases hb : 0 ≤ b
  · have hsubset : {n : ℕ | b < Y n ∧ Y n < 0} ⊆ (∅ : Set ℕ) := by
      intro n hn
      rcases hn with ⟨hgt, hneg⟩
      have : False := by omega
      simpa using this
    -- Proof comment: when `b ≥ 0`, no negative integer lies strictly above `b`.
    exact Set.Finite.subset (by simpa using (Set.finite_empty : (∅ : Set ℕ).Finite)) hsubset
  · let s : Finset ℤ := Finset.Icc (b + 1) (-1)
    have hs : {n : ℕ | b < Y n ∧ Y n < 0} ⊆ ⋃ z ∈ s, {n : ℕ | Y n = z} := by
      intro n hn
      rcases hn with ⟨hgt, hneg⟩
      have h1 : b + 1 ≤ Y n := by omega
      have h2 : Y n ≤ -1 := by omega
      have hyn : Y n ∈ s := by
        simp [s, h1, h2]
      exact Set.mem_iUnion.2 ⟨Y n, Set.mem_iUnion.2 ⟨hyn, by simp⟩⟩
    -- Proof comment: only the finitely many states in `{b + 1, ..., -1}` can occur here.
    refine Set.Finite.subset ?_ hs
    refine (s.finite_toSet).biUnion ?_
    intro z hz
    simpa using hfinite z

/-- A nearest-neighbor integer path that visits every state only
finitely often must eventually keep one sign, and then it is forced to tend to `-∞` or `+∞`. -/
theorem integerPath_tendsto_atBot_or_atTop_of_finiteVisits
    (Y : ℕ → ℤ)
    (hstep : ∀ n : ℕ, Y (n + 1) = Y n + 1 ∨ Y (n + 1) = Y n - 1)
    (hfinite : ∀ z : ℤ, Set.Finite {n : ℕ | Y n = z}) :
    Tendsto Y atTop atBot ∨ Tendsto Y atTop atTop := by
  have hnozero_eventually : ∀ᶠ n in atTop, Y n ≠ 0 := by
    have hnotFreq : ¬ ∃ᶠ n in atTop, Y n = 0 := by
      rw [Nat.frequently_atTop_iff_infinite]
      exact (hfinite 0).not_infinite
    rw [not_frequently] at hnotFreq
    simpa using hnotFreq
  rcases (eventually_atTop.1 hnozero_eventually) with ⟨N, hNtail⟩
  have hNnonzero : Y N ≠ 0 := hNtail N (le_rfl)
  by_cases hNpos : 0 < Y N
  · right
    have hpos : ∀ n : ℕ, N ≤ n → 0 < Y n :=
      integerPath_pos_of_no_zero_after Y hstep hNpos (fun n hn ↦ hNtail n hn)
    refine tendsto_atTop.2 ?_
    intro b
    by_cases hb : b ≤ 0
    · -- Proof comment: for nonpositive thresholds, eventual positivity is already enough.
      refine (eventually_ge_atTop N).mono ?_
      intro n hn
      exact le_trans hb (le_of_lt (hpos n hn))
    · have hfiniteSmall : Set.Finite {n : ℕ | 0 < Y n ∧ Y n < b} :=
        integerPath_smallPositiveValues_finite Y hfinite b
      have havoid : ∀ᶠ n in atTop, n ∉ {n : ℕ | 0 < Y n ∧ Y n < b} := by
        simpa [Nat.cofinite_eq_atTop] using hfiniteSmall.eventually_cofinite_notMem
      -- Proof comment: after the last visit to the finite positive band `{1, ..., b - 1}`, the
      -- path stays above that band forever.
      filter_upwards [havoid, eventually_ge_atTop N] with n hsmall hn
      have hposn : 0 < Y n := hpos n hn
      by_contra hlt
      exact hsmall ⟨hposn, lt_of_not_ge hlt⟩
  · left
    have hNneg : Y N < 0 := by omega
    have hneg : ∀ n : ℕ, N ≤ n → Y n < 0 :=
      integerPath_neg_of_no_zero_after Y hstep hNneg (fun n hn ↦ hNtail n hn)
    refine tendsto_atBot.2 ?_
    intro b
    have hfiniteBand : Set.Finite {n : ℕ | b < Y n ∧ Y n < 0} :=
      integerPath_negativeBand_finite Y hfinite b
    have havoid : ∀ᶠ n in atTop, n ∉ {n : ℕ | b < Y n ∧ Y n < 0} := by
      simpa [Nat.cofinite_eq_atTop] using hfiniteBand.eventually_cofinite_notMem
    -- Proof comment: once the path has left the finite negative band `(b, 0)`, it can never
    -- come back without revisiting one of those finitely many states.
    filter_upwards [havoid, eventually_ge_atTop N] with n hband hn
    have hnegn : Y n < 0 := hneg n hn
    by_contra hgt
    exact hband ⟨lt_of_not_ge hgt, hnegn⟩

end ProbabilityTheory
