/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Bipartiteness and odd cycles

A simple graph is bipartite exactly when it has no odd cycle. The module
relates this condition to the parity of all closed walks. An odd closed walk
has length at least three, and if it fails to be a cycle, it splits into two
shorter closed walks, one of odd length. Induction then gives an odd cycle.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 2.
-/

public section

universe u

namespace SimpleGraph

/-- An odd closed walk in a simple graph has at least three edges. -/
lemma Walk.threeLeLengthOfOddLoop {V : Type u} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hOdd : Odd w.length) : 3 ≤ w.length := by
  have hLengthNeOne : w.length ≠ 1 := by
    intro hLength
    have hZeroLt : 0 < w.length := by omega
    have hLengthLe : w.length ≤ 1 := by omega
    have hAdj : G.Adj (w.getVert 0) (w.getVert 1) :=
      w.adj_getVert_succ hZeroLt
    have hSame : w.getVert 0 = w.getVert 1 := by
      rw [w.getVert_zero, w.getVert_of_length_le hLengthLe]
    exact hAdj.ne hSame
  obtain ⟨k, hk⟩ := hOdd
  omega

/-- If the tail of a closed walk is not a path, a nonempty closed subwalk and its complement are both shorter. -/
lemma Walk.existsShorterLoopsOfNotIsPathTail {V : Type u} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hNotPath : ¬ w.tail.IsPath) :
    ∃ (u : V) (c : G.Walk u u) (r : G.Walk v v),
      c.length < w.length ∧ r.length < w.length ∧ c.length + r.length = w.length := by
  classical
  have hNotNil : ¬ w.Nil := by
    intro hNil
    cases hNil
    exact hNotPath Walk.IsPath.nil
  rw [Walk.isPath_iff_isSubwalk_imp_nil] at hNotPath
  push Not at hNotPath
  obtain ⟨u, c, hcSubwalk, hcNotNil⟩ := hNotPath
  have hcLengthLe := Walk.length_le_of_isSubwalk hcSubwalk
  obtain ⟨left, right, hSplit⟩ := hcSubwalk
  let r : G.Walk v v := (left.append right).cons (w.adj_snd hNotNil)
  refine ⟨u, c, r, ?_, ?_, ?_⟩
  · have hTailShort : w.tail.length < w.length := by
      have := w.length_tail_add_one hNotNil
      omega
    exact hcLengthLe.trans_lt hTailShort
  · have hPositive : 0 < c.length := Walk.not_nil_iff_lt_length.mp hcNotNil
    have hLengths := congrArg Walk.length hSplit
    have hTailLength := w.length_tail_add_one hNotNil
    dsimp only [r]
    simp only [Walk.length_append, Walk.length_cons] at hLengths ⊢
    omega
  · have hLengths := congrArg Walk.length hSplit
    have hTailLength := w.length_tail_add_one hNotNil
    dsimp only [r]
    simp only [Walk.length_append, Walk.length_cons] at hLengths ⊢
    omega

/-- Every odd non-cycle closed walk contains a strictly shorter odd closed walk. -/
lemma Walk.existsShorterOddLoopOfNotIsCycle {V : Type u} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hOdd : Odd w.length) (hNotCycle : ¬ w.IsCycle) :
    ∃ (u : V) (q : G.Walk u u), Odd q.length ∧ q.length < w.length := by
  have hNotPath : ¬ w.tail.IsPath := by
    intro hPath
    exact hNotCycle (Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨hPath, w.threeLeLengthOfOddLoop hOdd⟩)
  obtain ⟨u, c, r, hcShort, hrShort, hLengths⟩ :=
    w.existsShorterLoopsOfNotIsPathTail hNotPath
  by_cases hcOdd : Odd c.length
  · exact ⟨u, c, hcOdd, hcShort⟩
  · refine ⟨v, r, ?_, hrShort⟩
    have hSumOdd : Odd (c.length + r.length) := by
      rwa [hLengths]
    have hrNotEven : ¬ Even r.length := fun hrEven ↦
      hcOdd ((Nat.odd_add.mp hSumOdd).mpr hrEven)
    exact Nat.not_even_iff_odd.mp hrNotEven

/-- Every odd closed walk contains an odd cycle. -/
lemma Walk.existsOddCycleOfOddLoop {V : Type u} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hOdd : Odd w.length) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length := by
  refine Nat.strong_induction_on w.length (p := fun n ↦
    ∀ {v : V} (q : G.Walk v v), q.length = n → Odd q.length →
      ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length) ?_ w rfl hOdd
  intro n ih v q hLength hqOdd
  by_cases hqCycle : q.IsCycle
  · exact ⟨v, q, hqCycle, hqOdd⟩
  · obtain ⟨u, r, hrOdd, hrShort⟩ :=
      q.existsShorterOddLoopOfNotIsCycle hqOdd hqCycle
    have hrLength : r.length < n := by omega
    exact ih r.length hrLength r rfl hrOdd

/-- A simple graph is bipartite exactly when every cycle witness has non-odd length. -/
theorem isBipartite_iff_no_odd_cycle {V : Type u} (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ v : V, ∀ p : G.Walk v v, p.IsCycle → ¬ Odd p.length := by
  constructor
  · intro hBipartite v p _
    have hEven := two_colorable_iff_forall_loop_even.mp hBipartite
    exact Nat.not_odd_iff_even.mpr (hEven v p)
  · intro hNoOddCycle
    apply two_colorable_iff_forall_loop_even.mpr
    intro v p
    refine Nat.not_odd_iff_even.mp ?_
    intro hpOdd
    obtain ⟨u, c, hcCycle, hcOdd⟩ := p.existsOddCycleOfOddLoop hpOdd
    exact hNoOddCycle u c hcCycle hcOdd


namespace OddCycleHittingSet

/-- If every cycle in a graph has even length, then every closed walk in that graph has even length. -/
lemma evenLengthClosedWalkOfCycleEven {V : Type u} (H : SimpleGraph V)
    (hCycleEven : ∀ v : V, ∀ p : H.Walk v v, p.IsCycle → Even p.length) :
    ∀ v : V, ∀ p : H.Walk v v, Even p.length := by
  classical
  have hEven :
      ∀ n : ℕ, ∀ v : V, ∀ p : H.Walk v v, p.length = n → Even p.length := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih v p hpLen
    cases p with
    | nil =>
        -- The empty walk has length `0`.
        simp
    | @cons v w _ hvw q =>
        by_cases hshort : (SimpleGraph.Walk.cons hvw q).length < 3
        · -- A short closed walk is forced into the trivial even cases.
          cases q with
          | nil =>
              exact False.elim ((H.ne_of_adj hvw) rfl)
          | cons hwx r =>
              cases r with
              | nil =>
                  simp [SimpleGraph.Walk.length_cons]
              | cons hxy s =>
                  simp [SimpleGraph.Walk.length_cons] at hshort
                  omega
        · by_cases hpCycle : (SimpleGraph.Walk.cons hvw q).IsCycle
          · -- Cycles are even by the hypothesis supplied to the helper.
            simpa using hCycleEven v (SimpleGraph.Walk.cons hvw q) hpCycle
          · -- A non-cycle closed walk of length at least `3` contains a shorter nontrivial
            -- closed subwalk in its tail; apply induction to both pieces.
            have hlong : 3 ≤ (SimpleGraph.Walk.cons hvw q).length := by
              omega
            have hqNotPath : ¬ q.IsPath := by
              intro hqPath
              exact hpCycle <|
                (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length).2 <| by
                  simpa [SimpleGraph.Walk.length_cons] using And.intro hqPath hlong
            have hqHasSubwalk :
                ∃ x, ∃ r : H.Walk x x, r.IsSubwalk q ∧ ¬ r.Nil := by
              by_contra hNoSubwalk
              apply hqNotPath
              rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil]
              intro x r hrSub
              by_contra hrNotNil
              exact hNoSubwalk ⟨x, r, hrSub, hrNotNil⟩
            rcases hqHasSubwalk with ⟨x, r, hrSub, hrNotNil⟩
            rcases hrSub with ⟨a, b, hqDecomp⟩
            let s : H.Walk v v := (SimpleGraph.Walk.cons hvw a).append b
            have hrLenWalk : r.length < (SimpleGraph.Walk.cons hvw q).length := by
              rw [hqDecomp]
              simp [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
                Nat.add_left_comm, Nat.add_comm]
              have hrPos : 0 < r.length := by
                simpa [SimpleGraph.Walk.not_nil_iff_lt_length] using hrNotNil
              omega
            have hsLenWalk : s.length < (SimpleGraph.Walk.cons hvw q).length := by
              dsimp [s]
              rw [hqDecomp]
              simp [SimpleGraph.Walk.length_append, Nat.add_left_comm, Nat.add_comm]
              have hrPos : 0 < r.length := by
                simpa [SimpleGraph.Walk.not_nil_iff_lt_length] using hrNotNil
              omega
            have hrEven : Even r.length :=
              ih r.length (by simpa [hpLen] using hrLenWalk) x r rfl
            have hsEven : Even s.length :=
              ih s.length (by simpa [hpLen] using hsLenWalk) v s rfl
            have hpSplit : (SimpleGraph.Walk.cons hvw q).length = r.length + s.length := by
              dsimp [s]
              rw [hqDecomp]
              simp [SimpleGraph.Walk.length_append, Nat.add_assoc, Nat.add_left_comm,
                Nat.add_comm]
            rw [hpSplit]
            exact hrEven.add hsEven
  intro v p
  exact hEven p.length v p rfl

end OddCycleHittingSet

end SimpleGraph
