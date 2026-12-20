/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sequences escaping to infinity in norm

Every unbounded sequence in a normed additive group admits a subsequence
with strictly increasing indices and norm at least `k + 1` at index `k`.
An unbounded set contains a sequence with the same lower bound whose
norms are also strictly increasing.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 2.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 8.
-/

@[expose] public section

/-- An unbounded sequence in a normed additive group has a strictly increasing subsequence
whose norm at index `k` is at least `k + 1`. -/
theorem exists_strictMono_norm_ge_of_unbounded
    {E : Type*} [NormedAddCommGroup E] {ySeq : ℕ → E}
    (hy_unbounded : ¬ Bornology.IsBounded (Set.range ySeq)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖ySeq (φ k)‖ := by
  classical
  have hlargeTail : ∀ N : ℕ, ∀ R : ℝ, ∃ n ≥ N, R < ‖ySeq n‖ := by
    intro N R
    by_contra hNR
    apply hy_unbounded
    let B : ℝ := max R (Finset.sum (Finset.range N) fun i ↦ ‖ySeq i‖)
    refine (isBounded_iff_forall_norm_le (E := E) (s := Set.range ySeq)).2 ?_
    refine ⟨B, ?_⟩
    rintro x ⟨n, rfl⟩
    by_cases hn : n < N
    · -- Early indices are controlled by the finite initial sum.
      have hmem : n ∈ Finset.range N := by simpa using hn
      have hsum :
          ‖ySeq n‖ ≤ Finset.sum (Finset.range N) (fun i ↦ ‖ySeq i‖) := by
        exact Finset.single_le_sum (fun i _ ↦ norm_nonneg _) hmem
      exact hsum.trans (le_max_right _ _)
    · -- After the cutoff, the negated existence claim bounds every remaining norm by `R`.
      have htail : ‖ySeq n‖ ≤ R := by
        by_contra hR
        exact hNR ⟨n, Nat.le_of_not_lt hn, lt_of_not_ge hR⟩
      exact htail.trans (le_max_left _ _)
  let φ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hlargeTail 0 1))
      (fun k prev => Classical.choose (hlargeTail (prev + 1) ((k : ℝ) + 2)))
  have hφ_step :
      ∀ k, φ k < φ (k + 1) := by
    intro k
    have hk : φ k + 1 ≤ φ (k + 1) := by
      change φ k + 1 ≤ Classical.choose (hlargeTail (φ k + 1) ((k : ℝ) + 2))
      exact (Classical.choose_spec (hlargeTail (φ k + 1) ((k : ℝ) + 2))).1
    exact lt_of_lt_of_le (Nat.lt_succ_self _) hk
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_step
  refine ⟨φ, hφ_mono, ?_⟩
  intro k
  cases k with
  | zero =>
      simpa [φ] using le_of_lt (Classical.choose_spec (hlargeTail 0 1)).2
  | succ k =>
      have hk :
          (k : ℝ) + 2 ≤ ‖ySeq (φ (k + 1))‖ := by
        simpa [φ] using
          le_of_lt (Classical.choose_spec (hlargeTail (φ k + 1) ((k : ℝ) + 2))).2
      convert hk using 1
      have hEq : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
      simpa [Nat.cast_add] using hEq

/-- An unbounded set `C` contains a sequence with strictly increasing norms, with norm at
least `n + 1` at each index `n`. -/
theorem exists_strictMono_norm_seq_of_unbounded {E : Type*} [NormedAddCommGroup E]
    {C : Set (E)} (hCunbdd : ¬ Bornology.IsBounded C) :
    ∃ x : ℕ → E,
      (∀ n, x n ∈ C) ∧ StrictMono (fun n => ‖x n‖) ∧
        (∀ n : ℕ, (n : ℝ) + 1 ≤ ‖x n‖) := by
  classical
  have hforall : ∀ R : ℝ, ∃ x ∈ C, R < ‖x‖ := by
    intro R
    by_contra hR
    exact hCunbdd (isBounded_iff_forall_norm_le.mpr
      ⟨R, fun x hx => le_of_not_gt (fun hlt => hR ⟨x, hx, hlt⟩)⟩)
  obtain ⟨x0, hx0C, hx0_gt⟩ := hforall 1
  let x : ℕ → E :=
    Nat.rec x0 (fun _ xn => Classical.choose (hforall (‖xn‖ + 1)))
  have hx_mem : ∀ n, x n ∈ C := by
    intro n
    induction n with
    | zero =>
        simpa [x] using hx0C
    | succ n _ =>
        have hspec := Classical.choose_spec (hforall (‖x n‖ + 1))
        simpa [x] using hspec.1
  have hx_succ : ∀ n, ‖x n‖ + 1 < ‖x (n + 1)‖ := by
    intro n
    have hspec := Classical.choose_spec (hforall (‖x n‖ + 1))
    simpa [x] using hspec.2
  have hx_strict : StrictMono (fun n => ‖x n‖) := by
    refine strictMono_nat_of_lt_succ ?_
    intro n
    have h := hx_succ n
    linarith
  have hx_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ ‖x n‖ := by
    intro n
    induction n with
    | zero =>
        have : (1 : ℝ) ≤ ‖x0‖ := le_of_lt hx0_gt
        simpa [x] using this
    | succ n ih =>
        have hsucc : ‖x n‖ + 1 < ‖x (n + 1)‖ := hx_succ n
        have hsucc_le : ‖x n‖ + 1 ≤ ‖x (n + 1)‖ := le_of_lt hsucc
        have :
            (n : ℝ) + 1 + 1 ≤ ‖x (n + 1)‖ := by
          linarith [ih, hsucc_le]
        simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using this
  exact ⟨x, hx_mem, hx_strict, hx_ge⟩
