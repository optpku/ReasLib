/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic
public import ReasLib.Data.Stream.Iterate
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Set.Nat

/-!
# Partial sums and the range of a random-walk path

For a one-sided increment path, `pathPartialSum` gives the position starting at zero
and `rangeCount` counts the distinct positions visited through time `n`, including
the starting point. The module defines finite and infinite no-return events and
the event of infinitely many returns. Shifting the increment path identifies a
return to zero with a revisit to the position at the shift time. Counting times
with no later revisit gives deterministic bounds on the range.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory.RandomWalk

universe u

variable {E : Type u}

section PathSpace

variable [AddCommMonoid E]

/-- The partial sum `S_n = X₀ + ⋯ + X_{n-1}` of a one-sided increment path `ω`. -/
@[expose] def pathPartialSum (ω : ℕ → E) (n : ℕ) : E :=
  ∑ i ∈ Finset.range n, ω i

/-- The event that the walk never returns to the origin after time `0`. -/
@[expose] def neverReturnsToOrigin : Set (ℕ → E) :=
  {ω | ∀ n : ℕ, 0 < n → pathPartialSum ω n ≠ 0}

-- Proof sketch: unfold `pathPartialSum` at `0`; the finite sum over an empty range
-- vanishes.
/-- The zeroth partial sum of a path is the origin. -/
theorem pathPartialSum_zero (ω : ℕ → E) :
    pathPartialSum ω 0 = 0 := by
  simp [pathPartialSum]

-- Proof sketch: unfold `neverReturnsToOrigin`; membership is exactly the stated no-return
-- condition on positive times.
/-- Membership in `neverReturnsToOrigin` is the no-return condition for all positive times. -/
theorem mem_neverReturnsToOrigin_iff (ω : ℕ → E) :
    ω ∈ neverReturnsToOrigin ↔
      ∀ n : ℕ, 0 < n → pathPartialSum ω n ≠ 0 :=
  Iff.rfl

/-- The range count `R_n`, i.e. the number of distinct visited partial sums `S₀, …, S_n`. -/
@[expose] noncomputable def rangeCount (ω : ℕ → E) (n : ℕ) : ℕ :=
  (Set.range fun k : Fin (n + 1) ↦ pathPartialSum ω k).ncard

-- Proof sketch: at time `0` the walk has visited only the initial position `0`, so the image of
-- `range 1` under the partial-sum map is the singleton `{0}`.
/-- The initial range count is `1`, corresponding to the starting point alone. -/
theorem rangeCount_zero (ω : ℕ → E) :
    rangeCount ω 0 = 1 := by
  have h : (Set.range fun k : Fin (0 + 1) ↦ pathPartialSum ω k) = {0} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      have hk : (k : ℕ) = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp k.isLt)
      exact Set.mem_singleton_iff.mpr
        ((congrArg (pathPartialSum ω) hk).trans (pathPartialSum_zero ω))
    · rintro hx
      exact ⟨0, (pathPartialSum_zero ω).trans (Set.mem_singleton_iff.mp hx).symm⟩
  rw [rangeCount, h, Set.ncard_singleton]

/-- Splitting the path at time `k` decomposes the later partial sum
into the current partial sum plus the partial sum of the shifted path. -/
lemma pathPartialSum_add (ω : ℕ → E) (k j : ℕ) :
    pathPartialSum ω (k + j) =
      pathPartialSum ω k + pathPartialSum ((Stream'.tail^[k]) ω) j := by
  -- Proof comment: split the finite sum at `k`, then rewrite the tail coordinates as shifted
  -- original coordinates.
  simp only [pathPartialSum, Finset.sum_range_add]
  refine congrArg (fun s : E => (∑ i ∈ Finset.range k, ω i) + s) ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (Stream'.iterate_tail_apply ω k i).symm

/-- The event that the partial sums of `X` return to zero infinitely often at positive times. -/
@[expose] def returnsToZeroInfinitelyOften {Ω : Type*} (X : ℕ → Ω → E) : Set Ω :=
  {ω | Filter.Frequently (fun n : ℕ ↦ pathPartialSum (fun k ↦ X k ω) (n + 1) = 0) Filter.atTop}

/-- The infinite-return event is given by frequent vanishing of the partial sum at time `n + 1`. -/
theorem returnsToZeroInfinitelyOften_def {Ω : Type*} (X : ℕ → Ω → E) :
    returnsToZeroInfinitelyOften X =
      {ω |
        Filter.Frequently
          (fun n : ℕ ↦ pathPartialSum (fun k ↦ X k ω) (n + 1) = 0)
          Filter.atTop} := by
  rfl

/-- If the partial sum at each time is revisited at some strictly later time, then the partial
sums at positive times return to zero infinitely often. -/
lemma frequently_pathPartialSum_zero_of_revisit (ω : ℕ → E)
    (hrevisit :
      ∀ n : ℕ, ∃ j : ℕ, 0 < j ∧
        pathPartialSum ω (n + j) = pathPartialSum ω n) :
    Filter.Frequently
      (fun n : ℕ ↦ pathPartialSum ω (n + 1) = 0) Filter.atTop := by
  have hreturnAfter :
      ∀ N : ℕ, ∃ m : ℕ, N < m ∧ pathPartialSum ω m = 0 := by
    intro N
    induction N with
    | zero =>
        rcases hrevisit 0 with ⟨j, hjpos, hjEq⟩
        refine ⟨j, hjpos, ?_⟩
        simpa [pathPartialSum_zero] using hjEq
    | succ N ih =>
        rcases ih with ⟨m, hmgt, hmzero⟩
        rcases hrevisit m with ⟨j, hjpos, hjEq⟩
        refine ⟨m + j, ?_, ?_⟩
        · omega
        · simpa [hmzero] using hjEq
  rw [Filter.frequently_atTop']
  intro a
  rcases hreturnAfter (a + 1) with ⟨m, hmgt, hmzero⟩
  refine ⟨m - 1, ?_, ?_⟩
  · omega
  · have hmpos : 0 < m := lt_trans (Nat.succ_pos a) hmgt
    have hidx : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hmpos)
    simpa [hidx] using hmzero

end PathSpace

section Measurability

variable [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- Each finite random-walk partial sum on path space is measurable. -/
theorem measurable_pathPartialSum (n : ℕ) :
    Measurable (fun ω : ℕ → E ↦ pathPartialSum ω n) := by
  simpa [pathPartialSum] using
    Finset.measurable_sum (Finset.range n) fun i _ ↦ measurable_pi_apply i

variable [MeasurableSingletonClass E]

/-- The no-return event is measurable on path space once addition and singleton fibers are
measurable on the state space. -/
theorem measurableSet_neverReturnsToOrigin :
    MeasurableSet (neverReturnsToOrigin : Set (ℕ → E)) := by
  have h_eq :
      (neverReturnsToOrigin : Set (ℕ → E)) =
        ⋂ n : {n : ℕ // 0 < n},
          (fun ω : ℕ → E ↦ pathPartialSum ω n.1) ⁻¹' ({(0 : E)}ᶜ) := by
    ext ω
    simp [neverReturnsToOrigin]
  rw [h_eq]
  refine MeasurableSet.iInter fun n ↦ ?_
  exact measurable_pathPartialSum n.1
    (measurableSet_singleton (0 : E)).compl

end Measurability

section Cancellative

variable [AddCancelCommMonoid E]

/-- The event that the first `m` positive partial sums avoid the
origin. -/
@[expose] def avoidsOriginPrefix (m : ℕ) : Set (ℕ → E) :=
  {ω | ∀ n : ℕ, 0 < n → n ≤ m → pathPartialSum ω n ≠ 0}

/-- Membership in `avoidsOriginPrefix m` is exactly the finite
no-return condition up to time `m`. -/
lemma mem_avoidsOriginPrefix_iff (m : ℕ) (ω : ℕ → E) :
    ω ∈ avoidsOriginPrefix m ↔
      ∀ n : ℕ, 0 < n → n ≤ m → pathPartialSum ω n ≠ 0 :=
  Iff.rfl

section Measurability

variable [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSingletonClass E]

/-- The finite-horizon no-return event is measurable. -/
lemma measurableSet_avoidsOriginPrefix (m : ℕ) :
    MeasurableSet (avoidsOriginPrefix (E := E) m : Set (ℕ → E)) := by
  -- Proof comment: this is a finite-level analogue of `measurableSet_neverReturnsToOrigin`,
  -- now intersecting only the positive times `n ≤ m`.
  have h_eq :
      (avoidsOriginPrefix (E := E) m : Set (ℕ → E)) =
        ⋂ n : {n : ℕ // 0 < n ∧ n ≤ m},
          (fun ω : ℕ → E ↦ pathPartialSum ω n.1) ⁻¹' ({(0 : E)}ᶜ) := by
    ext ω
    simp [avoidsOriginPrefix]
  rw [h_eq]
  refine MeasurableSet.iInter fun n ↦ ?_
  exact measurable_pathPartialSum n.1
    (measurableSet_singleton (0 : E)).compl

end Measurability

/-- After shifting by `k`, the infinite no-return event says that the
original walk never revisits the position reached at time `k`. -/
lemma mem_neverReturnsToOrigin_iterate_tail_iff (ω : ℕ → E) (k : ℕ) :
    (Stream'.tail^[k]) ω ∈ neverReturnsToOrigin ↔
      ∀ j : ℕ, 0 < j →
        pathPartialSum ω (k + j) ≠ pathPartialSum ω k := by
  constructor
  · intro h j hj hEq
    -- Proof comment: if the walk revisited `S_k` at time `k + j`, then the shifted partial sum at
    -- time `j` would vanish, contradicting no return for the shifted path.
    have hShift : pathPartialSum ((Stream'.tail^[k]) ω) j ≠ 0 :=
      (mem_neverReturnsToOrigin_iff ((Stream'.tail^[k]) ω)).mp h j hj
    have hEq' :
        pathPartialSum ω k +
            pathPartialSum ((Stream'.tail^[k]) ω) j =
          pathPartialSum ω k := by
      simpa [pathPartialSum_add] using hEq
    have hEq'' :
        pathPartialSum ω k +
            pathPartialSum ((Stream'.tail^[k]) ω) j =
          pathPartialSum ω k + 0 := by
      simpa using hEq'
    exact hShift (add_left_cancel hEq'')
  · intro h
    -- Proof comment: a zero shifted partial sum forces equality `S_{k+j} = S_k` after
    -- recombining the split sum.
    exact
      (mem_neverReturnsToOrigin_iff ((Stream'.tail^[k]) ω)).2 <| by
        intro j hj hZero
        apply h j hj
        rw [pathPartialSum_add, hZero, add_zero]

/-- After shifting by `k`, the finite no-return event up to time `m`
matches the original walk avoiding a revisit to `S_k` during the next `m` steps. -/
lemma mem_avoidsOriginPrefix_iterate_tail_iff (ω : ℕ → E) (k m : ℕ) :
    (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m ↔
      ∀ j : ℕ, 0 < j → j ≤ m →
        pathPartialSum ω (k + j) ≠ pathPartialSum ω k := by
  constructor
  · intro h j hj hjm hEq
    -- Proof comment: the same cancellation argument as the infinite-horizon case works with the
    -- extra side condition `j ≤ m`.
    have hShift : pathPartialSum ((Stream'.tail^[k]) ω) j ≠ 0 :=
      (mem_avoidsOriginPrefix_iff (E := E) m ((Stream'.tail^[k]) ω)).mp h j hj hjm
    have hEq' :
        pathPartialSum ω k +
            pathPartialSum ((Stream'.tail^[k]) ω) j =
          pathPartialSum ω k := by
      simpa [pathPartialSum_add] using hEq
    have hEq'' :
        pathPartialSum ω k +
            pathPartialSum ((Stream'.tail^[k]) ω) j =
          pathPartialSum ω k + 0 := by
      simpa using hEq'
    exact hShift (add_left_cancel hEq'')
  · intro h
    -- Proof comment: a zero shifted partial sum yields the forbidden revisit in the original
    -- walk within the prescribed prefix window.
    exact
      (mem_avoidsOriginPrefix_iff (E := E) m ((Stream'.tail^[k]) ω)).2 <| by
        intro j hj hjm hZero
        apply h j hj hjm
        rw [pathPartialSum_add, hZero, add_zero]

/-- The times whose shifted path never returns to the origin inject into
the visited partial sums up to time `n`. -/
lemma ncard_neverReturnsTimes_le_rangeCount (ω : ℕ → E) (n : ℕ) :
    {k : ℕ | k < n ∧ (Stream'.tail^[k]) ω ∈ neverReturnsToOrigin}.ncard ≤
      rangeCount ω n := by
  let s : Set ℕ := {k | k < n ∧ (Stream'.tail^[k]) ω ∈ neverReturnsToOrigin}
  have hsRange : s.ncard ≤ rangeCount ω n := by
    -- Proof comment: send each no-return time `k < n` to the visited value `S_k`; the no-return
    -- property makes this map injective on the chosen times.
    refine Set.ncard_le_ncard_of_injOn
      (s := s)
      (t := Set.range fun k : Fin (n + 1) ↦ pathPartialSum ω k)
      (f := fun k ↦ pathPartialSum ω k)
      ?_ ?_ (Set.finite_range _)
    · intro k hk
      exact ⟨⟨k, Nat.lt_succ_of_lt hk.1⟩, rfl⟩
    · intro i hi j hj hij
      by_cases hEq : i = j
      · exact hEq
      · rcases lt_or_gt_of_ne hEq with hijlt | hjilt
        · have hiNever :=
            (mem_neverReturnsToOrigin_iterate_tail_iff (E := E) ω i).mp hi.2
          have hstep : 0 < j - i := by
            omega
          have hcontr := hiNever (j - i) hstep
          have hEq' :
              pathPartialSum ω (i + (j - i)) = pathPartialSum ω i := by
            simpa [Nat.add_sub_of_le hijlt.le] using hij.symm
          exact (hcontr hEq').elim
        · have hjNever :=
            (mem_neverReturnsToOrigin_iterate_tail_iff (E := E) ω j).mp hj.2
          have hstep : 0 < i - j := by
            omega
          have hcontr := hjNever (i - j) hstep
          have hEq' :
              pathPartialSum ω (j + (i - j)) = pathPartialSum ω j := by
            simpa [Nat.add_sub_of_le hjilt.le] using hij
          exact (hcontr hEq').elim
  simpa [s] using hsRange

/-- Every visited value up to time `n` is represented either by a last
occurrence in the suffix interval `[n - m, n]` or by a time whose next `m` steps avoid a revisit. -/
lemma rangeCount_le_suffix_add_ncard_avoidsOriginPrefix (ω : ℕ → E) {m n : ℕ}
    (hmn : m ≤ n) :
    rangeCount ω n ≤
      (m + 1) +
        {k : ℕ | k < n ∧ (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m}.ncard := by
  classical
  let visited : Set E := Set.range fun k : Fin (n + 1) ↦ pathPartialSum ω k
  let suffix : Set ℕ := Set.Icc (n - m) n
  let good : Set ℕ := {k | k < n ∧ (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m}
  let lastOccurrence : E → ℕ :=
    fun x ↦ Nat.findGreatest (fun k ↦ pathPartialSum ω k = x) n
  let suffixFinite : suffix.Finite := (Set.finite_le_nat n).subset fun _ hk ↦ hk.2
  let goodFinite : good.Finite := (Set.finite_lt_nat n).subset fun _ hk ↦ hk.1
  have hsuffixNat :
      suffix.ncard = n + 1 - (n - m) := by
    change (Set.Icc (n - m) n).ncard = n + 1 - (n - m)
    exact Set.ncard_Icc_nat (n - m) n
  have hsuffixCard : suffix.ncard = m + 1 := by
    omega
  have hcover : visited.ncard ≤ (suffix ∪ good).ncard := by
    -- Proof comment: choose for each visited value its last occurrence up to time `n`; distinct
    -- visited values have distinct last occurrences.
    refine Set.ncard_le_ncard_of_injOn
      (s := visited)
      (t := suffix ∪ good)
      (f := lastOccurrence)
      ?_
      ?_
      (suffixFinite.union goodFinite)
    · intro x hx
      rcases hx with ⟨i, rfl⟩
      let k : ℕ := lastOccurrence (pathPartialSum ω i)
      have hk_le : k ≤ n := Nat.findGreatest_le _
      have hk_eq :
          pathPartialSum ω k = pathPartialSum ω i := by
        exact
          Nat.findGreatest_spec
            (P := fun l ↦ pathPartialSum ω l = pathPartialSum ω i)
            (Nat.lt_succ_iff.mp i.2) rfl
      by_cases hsuf : n - m ≤ k
      · exact Or.inl ⟨hsuf, hk_le⟩
      · have hk_lt_sub : k < n - m := lt_of_not_ge hsuf
        have hk_lt_n : k < n := by
          omega
        have hgoodMem : (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m := by
          rw [mem_avoidsOriginPrefix_iterate_tail_iff]
          intro j hj hjm hEq
          have hk_j_le_n : k + j ≤ n := by
            omega
          have hk_lt_kj : k < k + j := by
            omega
          have hnot :
              ¬ pathPartialSum ω (k + j) = pathPartialSum ω i := by
            exact
              Nat.findGreatest_is_greatest
                (P := fun l ↦ pathPartialSum ω l = pathPartialSum ω i)
                hk_lt_kj hk_j_le_n
          have hEq' :
              pathPartialSum ω (k + j) = pathPartialSum ω i := by
            simpa [hk_eq] using hEq
          exact (hnot hEq').elim
        exact Or.inr ⟨hk_lt_n, hgoodMem⟩
    · intro x hx y hy hxy
      rcases hx with ⟨i, hi⟩
      rcases hy with ⟨j, hj⟩
      have hxSpec :
          pathPartialSum ω (lastOccurrence x) = x := by
        exact
          Nat.findGreatest_spec
            (P := fun k ↦ pathPartialSum ω k = x)
            (Nat.lt_succ_iff.mp i.2) (by simpa using hi)
      have hySpec :
          pathPartialSum ω (lastOccurrence y) = y := by
        exact
          Nat.findGreatest_spec
            (P := fun k ↦ pathPartialSum ω k = y)
            (Nat.lt_succ_iff.mp j.2) (by simpa using hj)
      calc
        x = pathPartialSum ω (lastOccurrence x) := hxSpec.symm
        _ = pathPartialSum ω (lastOccurrence y) := by rw [hxy]
        _ = y := hySpec
  calc
    rangeCount ω n = visited.ncard := rfl
    _ ≤ (suffix ∪ good).ncard := hcover
    _ ≤ suffix.ncard + good.ncard := Set.ncard_union_le _ _
    _ =
        (m + 1) +
          {k : ℕ | k < n ∧ (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m}.ncard := by
      simp [good, hsuffixCard]

end Cancellative

end ProbabilityTheory.RandomWalk
