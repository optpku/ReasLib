/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# Median-of-medians selection

`List.MedianOfMedians.selectDescending` selects a zero-based descending
rank from a list. It takes medians of complete groups of five, recursively
chooses a pivot from those medians, and partitions the input into values
above, equal to, and below the pivot.

For a valid rank and fuel at least the input length, the returned value
occurs in the list and its tie block contains the requested rank. The
algorithm also returns the exact number of occurrences strictly above
that value and performs at most 60 comparisons per input element in total,
in the sense of a bound of `60 * xs.length` on the comparison counter increase.
-/

public section

namespace List.MedianOfMedians

/-- Perform one comparison and charge one unit. -/
@[expose]
def compareCharged {α : Type} [Ord α] (left right : α) : StateM ℕ Ordering := do
  _root_.modify (· + 1)
  return compare left right

/-- Insert into a sorted group, charging the comparisons used to find the insertion point. -/
private def insertCharged {α : Type} [Ord α] (value : α) : List α → StateM ℕ (List α)
  | [] => pure [value]
  | first :: rest => do
    match ← compareCharged value first with
    | .gt => return first :: (← insertCharged value rest)
    | _ => return value :: first :: rest

/-- Sort each full group of five and collect its median. The final partial group contributes to the partition only. -/
private def groupMedians {α : Type} [Ord α] : List α → StateM ℕ (List α)
  | first :: second :: third :: fourth :: fifth :: rest => do
    let sorted ← [second, third, fourth, fifth].foldlM
      (fun group value ↦ insertCharged value group) [first]
    return sorted[2]?.getD third :: (← groupMedians rest)
  | _ => pure []

/-- State sequencing passes the updated charge to the next step. -/
private lemma stateRun_bind {α β : Type} (step : StateM ℕ α) (next : α → StateM ℕ β) (c : ℕ) :
    (step >>= next).run c = (next (step.run c).1).run (step.run c).2 := by
  -- The identity monad exposes the state pair directly.
  rfl

/-- A pure state computation leaves the charge unchanged. -/
private lemma stateRun_pure {α : Type} (value : α) (c : ℕ) :
    (pure value : StateM ℕ α).run c = (value, c) := by
  -- A pure step returns the incoming charge.
  rfl

/-- A charged comparison advances the count by one. -/
lemma compareCharged_run {α : Type} [Ord α] (a b : α) (c : ℕ) :
    (compareCharged a b).run c = (compare a b, c + 1) := by
  -- A comparison performs exactly one state update.
  rfl

/-- Insertion preserves order and occurrences and inspects
at most the length of the input list. -/
private lemma insertCharged_spec {α : Type} [LinearOrder α] (x : α)
    (xs : List α) (hs : xs.Pairwise (· ≤ ·)) (c : ℕ) :
    let out := (insertCharged x xs).run c
    out.1.Perm (x :: xs) ∧ out.1.Pairwise (· ≤ ·) ∧ out.2 ≤ c + xs.length := by
  induction xs generalizing c with
  | nil =>
    -- An empty slot needs no comparison.
    rw [insertCharged, stateRun_pure]
    exact ⟨List.Perm.refl _, List.pairwise_singleton _ _, le_rfl⟩
  | cons y ys ih =>
    obtain ⟨hy, hsorted⟩ := List.pairwise_cons.mp hs
    simp only [insertCharged, stateRun_bind, compareCharged_run]
    by_cases h : y < x
    · -- Recurse into the tail, then restore the first element.
      rw [compare_gt_iff_gt.mpr h]
      obtain ⟨hp, hs', hc⟩ := ih hsorted (c + 1)
      refine ⟨(hp.cons y).trans (List.Perm.swap x y ys), List.pairwise_cons.mpr ⟨?_, hs'⟩, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp (hp.mem_iff.mp hz) with rfl | hz
        · exact h.le
        · exact hy z hz
      · have hlen : c + 1 + ys.length = c + (y :: ys).length := by
          simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
        exact hc.trans_eq hlen
    · -- If the inserted element is no larger, it goes at the front.
      have hle : x ≤ y := le_of_not_gt h
      have hfront : (x :: y :: ys).Pairwise (· ≤ ·) := by
        refine List.pairwise_cons.mpr ⟨?_, hs⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hle
        · exact hle.trans (hy z hz)
      have hstep : (c + 1) ≤ c + (y :: ys).length := by simp
      rcases hle.lt_or_eq with hlt | heq
      · simp only [compare_lt_iff_lt.mpr hlt, stateRun_pure]
        exact ⟨List.Perm.refl _, hfront, hstep⟩
      · simp only [compare_eq_iff_eq.mpr heq, stateRun_pure]
        exact ⟨List.Perm.refl _, hfront, hstep⟩

/-- The insertion fold sorts the initial list together with
the added entries, with a triangular bound on its comparisons. -/
private lemma insertionFold_spec {α : Type} [LinearOrder α] (added initial : List α)
    (hs : initial.Pairwise (· ≤ ·)) (c : ℕ) :
    let out := (added.foldlM (fun group value ↦ insertCharged value group) initial).run c
    out.1.Perm (added ++ initial) ∧ out.1.Pairwise (· ≤ ·) ∧
      2 * out.2 + initial.length * (initial.length - 1) ≤
        2 * c + (added.length + initial.length) * (added.length + initial.length - 1) := by
  induction added generalizing initial c with
  | nil =>
    -- The starting list is already sorted.
    rw [List.foldlM_nil, stateRun_pure]
    refine ⟨List.Perm.refl _, hs, ?_⟩
    simp only [List.length_nil, Nat.zero_add, le_refl]
  | cons a as ih =>
    -- Insert the next entry; the triangular bound increases by the old length.
    simp only [List.foldlM_cons, stateRun_bind]
    obtain ⟨hp, hs', hc⟩ := insertCharged_spec a initial hs c
    obtain ⟨hq, ht, hd⟩ := ih _ hs' _
    have hl := hp.length_eq
    simp only [List.length_cons] at hl
    refine ⟨hq.trans ((List.Perm.append_left as hp).trans ?_), ht, ?_⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (List.perm_append_singleton a as).append_right initial
    · rw [hl] at hd
      have htotal : as.length + (initial.length + 1) = (a :: as).length + initial.length := by
        simp only [List.length_cons]
        omega
      rw [htotal] at hd
      have htri : (initial.length + 1) * (initial.length + 1 - 1) =
          initial.length * (initial.length - 1) + 2 * initial.length := by
        cases he : initial.length with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          ring
      rw [htri] at hd
      omega

/-- A five-element sorted list has a middle occurrence
that certifies three entries on either weak side. -/
private lemma medianFive_spec {α : Type} [LinearOrder α] (xs : List α)
    (hsize : xs.length = 5) (hs : xs.Pairwise (· ≤ ·)) (fallback : α) :
    let mid := xs[2]?.getD fallback
    mid ∈ xs ∧ ∀ p : α,
      (mid ≤ p → 3 ≤ xs.countP (fun v ↦ decide (v ≤ p))) ∧
      (p ≤ mid → 3 ≤ xs.countP (fun v ↦ decide (p ≤ v))) := by
  -- Name the three central-or-lower and the three central-or-upper occurrences.
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨m, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  all_goals try
    simp at hsize
    done
  have hzero : rest.length = 0 := by
    simp only [List.length_cons] at hsize
    omega
  have hr : rest = [] := List.length_eq_zero_iff.mp hzero
  subst rest
  have ham : a ≤ m := by
    refine (List.pairwise_cons.mp hs).1 _ ?_
    simp
  have htail := (List.pairwise_cons.mp hs).2
  have hbm : b ≤ m := (List.pairwise_cons.mp htail).1 _ List.mem_cons_self
  have hmid := (List.pairwise_cons.mp htail).2
  have hmd : m ≤ d := (List.pairwise_cons.mp hmid).1 _ List.mem_cons_self
  have hme : m ≤ e := (List.pairwise_cons.mp hmid).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun p ↦ ⟨?_, ?_⟩⟩
  · intro hp
    have hp' : m ≤ p := hp
    simp only [List.countP_cons, decide_eq_true_eq, ham.trans hp', hbm.trans hp', hp', ite_true]
    omega
  · intro hp
    have hp' : p ≤ m := hp
    simp only [List.countP_cons, decide_eq_true_eq, hp'.trans hmd, hp'.trans hme, hp', ite_true]
    omega

/-- The sampled medians are input occurrences, one per
full group, and each median certifies three occurrences on each weak side. -/
private lemma groupMedians_spec {α : Type} [LinearOrder α] (xs : List α) (c : ℕ) :
    let out := (groupMedians xs).run c
    out.1.length = xs.length / 5 ∧ (∀ m ∈ out.1, m ∈ xs) ∧
      out.2 ≤ c + 10 * (xs.length / 5) ∧ ∀ p : α,
        3 * out.1.countP (fun v ↦ decide (v ≤ p)) ≤ xs.countP (fun v ↦ decide (v ≤ p)) ∧
        3 * out.1.countP (fun v ↦ decide (p ≤ v)) ≤ xs.countP (fun v ↦ decide (p ≤ v)) := by
  -- Work one full block at a time; short final blocks contribute no medians.
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨m, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  all_goals try
    rw [groupMedians, stateRun_pure]
    all_goals simp
  let block := ([b, m, d, e] : List α)
  let sorted := (block.foldlM (fun group value ↦ insertCharged value group) [a]).run c
  obtain ⟨hp, hsort, hcost⟩ := insertionFold_spec block [a] (List.pairwise_singleton _ _) c
  have hsupport : sorted.1.Perm [a, b, m, d, e] := hp.trans (List.perm_append_singleton a block)
  have hsize : sorted.1.length = 5 := hsupport.length_eq
  obtain ⟨hm, hmedian⟩ := medianFive_spec sorted.1 hsize hsort m
  obtain ⟨hlen, hmem, hcharge, hcounts⟩ := groupMedians_spec rest sorted.2
  have hcost' : sorted.2 ≤ c + 10 := by
    have hc : 2 * sorted.2 + 1 * (1 - 1) ≤ 2 * c + (4 + 1) * (4 + 1 - 1) := hcost
    omega
  have hlen' : (a :: b :: m :: d :: e :: rest).length / 5 = rest.length / 5 + 1 := by
    simp only [List.length_cons]
    omega
  have hrun : (groupMedians (a :: b :: m :: d :: e :: rest)).run c =
      (sorted.1[2]?.getD m :: ((groupMedians rest).run sorted.2).1,
        ((groupMedians rest).run sorted.2).2) := by
    rw [groupMedians]
    rfl
  rw [hrun]
  refine ⟨?_, ?_, ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · rw [hlen']
    exact congrArg (· + 1) hlen
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_left _ (hsupport.mem_iff.mp hm)
    · exact List.mem_append_right [a, b, m, d, e] (hmem x hx)
  · rw [hlen']
    omega
  · -- Count occurrences in the block and tail separately, retaining duplicates.
    have hsplit : (a :: b :: m :: d :: e :: rest).countP (fun v ↦ decide (v ≤ p)) =
        [a, b, m, d, e].countP (fun v ↦ decide (v ≤ p)) +
          rest.countP (fun v ↦ decide (v ≤ p)) :=
      @List.countP_append _ _ [a, b, m, d, e] rest
    rw [hsplit, ← hsupport.countP_eq]
    simp only [List.countP_cons, decide_eq_true_eq]
    split
    · rename_i h
      have := (hmedian p).1 h
      have := (hcounts p).1
      omega
    · have := (hcounts p).1
      omega
  · have hsplit : (a :: b :: m :: d :: e :: rest).countP (fun v ↦ decide (p ≤ v)) =
        [a, b, m, d, e].countP (fun v ↦ decide (p ≤ v)) +
          rest.countP (fun v ↦ decide (p ≤ v)) :=
      @List.countP_append _ _ [a, b, m, d, e] rest
    rw [hsplit, ← hsupport.countP_eq]
    simp only [List.countP_cons, decide_eq_true_eq]
    split
    · rename_i h
      have := (hmedian p).2 h
      have := (hcounts p).2
      omega
    · have := (hcounts p).2
      omega
termination_by xs.length
decreasing_by
  simp_wf
  omega

/-- A partition step records a strict occurrence or a tie. -/
private def partitionStep {α : Type} [Ord α] (pivot : α)
    (acc : List α × List α × ℕ) (value : α) : StateM ℕ (List α × List α × ℕ) := do
  let (above, below, ties) := acc
  match ← compareCharged value pivot with
  | .gt => return (value :: above, below, ties)
  | .lt => return (above, value :: below, ties)
  | .eq => return (above, below, ties + 1)

/-- Partition produces the two reversed strict filters,
and counts ties and comparisons exactly. -/
private lemma partitionFold_run {α : Type} [LinearOrder α] (p : α) (xs up down : List α)
    (ties c : ℕ) :
    (xs.foldlM (partitionStep p) (up, down, ties)).run c =
      (((xs.filter fun x ↦ decide (p < x)).reverse ++ up,
        (xs.filter fun x ↦ decide (x < p)).reverse ++ down,
        ties + xs.countP (fun x ↦ decide (x = p))), c + xs.length) := by
  induction xs generalizing up down ties c with
  | nil =>
    -- No entries have been assigned, so the accumulators are unchanged.
    rw [List.foldlM_nil, stateRun_pure]
    rfl
  | cons x xs ih =>
    -- Each of the three buckets receives precisely the contribution of this comparison.
    simp only [List.foldlM_cons, stateRun_bind, partitionStep, compareCharged_run]
    rcases lt_trichotomy x p with h | rfl | h
    · have hgt := not_lt_of_ge h.le
      simp only [compare_lt_iff_lt.mpr h, stateRun_pure, ih,
        List.filter_cons, List.countP_cons, decide_eq_true_eq, h, hgt, h.ne, ite_true, ite_false,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        Nat.add_zero, Nat.add_right_comm, Nat.add_assoc]
    · simp only [compare_eq_iff_eq.mpr rfl, stateRun_pure, ih,
        List.filter_cons, List.countP_cons, decide_eq_true_eq, lt_irrefl, ite_true, ite_false,
        List.length_cons, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1]
    · have hlt := not_lt_of_ge h.le
      simp only [compare_gt_iff_gt.mpr h, stateRun_pure, ih,
        List.filter_cons, List.countP_cons, decide_eq_true_eq, h, hlt, h.ne', ite_true, ite_false,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        Nat.add_zero, Nat.add_right_comm, Nat.add_assoc]

/-- Partitioning at `pivot` preserves the count of any
predicate, with ties contributing only when the pivot satisfies that predicate. -/
private lemma countP_partition {α : Type} [LinearOrder α] (xs : List α) (pivot : α)
    (test : α → Bool) :
    xs.countP test = (xs.filter (fun x ↦ decide (pivot < x))).countP test +
      (xs.filter (fun x ↦ decide (x < pivot))).countP test +
      (if test pivot then xs.countP (fun x ↦ decide (x = pivot)) else 0) := by
  induction xs with
  | nil =>
    -- Every bucket starts empty.
    simp
  | cons x xs ih =>
    -- The head contributes exactly once, according to its comparison with the pivot.
    rcases lt_trichotomy x pivot with h | rfl | h
    · simp only [List.filter_cons, decide_eq_true_eq, h, not_lt_of_ge h.le, h.ne,
        ite_true, ite_false, List.countP_cons, Nat.add_zero]
      omega
    · simp only [List.filter_cons, decide_eq_true_eq, lt_irrefl, ite_false,
        List.countP_cons, ite_true]
      by_cases ht : test x = true
      · simp only [ht, ite_true] at ih ⊢
        omega
      · simp only [ht] at ih ⊢
        exact ih
    · simp only [List.filter_cons, decide_eq_true_eq, h, not_lt_of_ge h.le, h.ne',
        ite_true, ite_false, List.countP_cons, Nat.add_zero]
      omega

/-- A weak upper count is the strict upper count plus ties. -/
lemma _root_.List.countP_le_eq_countP_lt_add_countP_eq {α : Type} [LinearOrder α] (xs : List α) (pivot : α) :
    xs.countP (fun x ↦ decide (pivot ≤ x)) = xs.countP (fun x ↦ decide (pivot < x)) +
      xs.countP (fun x ↦ decide (x = pivot)) := by
  -- On the strict upper bucket the test is always true, and on the lower bucket never.
  have h := countP_partition xs pivot (fun x ↦ decide (pivot ≤ x))
  simp only [List.countP_filter, decide_eq_true_eq, le_refl, ite_true] at h
  have hup : xs.countP (fun x ↦ decide (pivot ≤ x) && decide (pivot < x)) =
      xs.countP (fun x ↦ decide (pivot < x)) := by
    refine List.countP_congr fun x _ ↦ ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_iff_right_of_imp le_of_lt]
  have hdown : xs.countP (fun x ↦ decide (pivot ≤ x) && decide (x < pivot)) = 0 := by
    refine Nat.eq_zero_of_not_pos ?_
    intro hpos
    obtain ⟨x, _, hx⟩ := List.countP_pos_iff.mp hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    exact (not_lt_of_ge hx.1) hx.2
  simpa only [hup, hdown, Nat.add_zero] using h

/-- Complementary predicates count every occurrence once. -/
private lemma countP_complement {α : Type} (xs : List α) (test : α → Prop)
    [DecidablePred test] :
    xs.countP (fun x ↦ decide (test x)) + xs.countP (fun x ↦ decide (¬test x)) = xs.length := by
  -- Translate the Boolean complement law to propositional predicates.
  simpa only [decide_eq_true_eq] using
    (xs.length_eq_countP_add_countP (fun x ↦ decide (test x))).symm

/-- Filtering by a consequence of a test preserves its count. -/
private lemma countP_filter_of_imp {α : Type} (xs : List α) (test keep : α → Bool)
    (h : ∀ x, test x = true → keep x = true) : (xs.filter keep).countP test = xs.countP test := by
  -- The conjunction with the filter is equivalent to the original test.
  rw [List.countP_filter]
  refine List.countP_congr fun x _ ↦ ?_
  simp only [Bool.and_eq_true, and_iff_left_of_imp (h x)]

/-- On a filter where a predicate is true everywhere, its
count is the length of the filter. -/
private lemma countP_filter_of_all {α : Type} (xs : List α) (test keep : α → Bool)
    (h : ∀ x, keep x = true → test x = true) :
    (xs.filter keep).countP test = (xs.filter keep).length := by
  -- Every retained occurrence is counted.
  rw [List.countP_filter, ← List.countP_eq_length_filter]
  refine List.countP_congr fun x _ ↦ ?_
  simp only [Bool.and_eq_true, and_iff_right_of_imp (h x)]

/-- For a cutoff above the pivot, its strict and weak upper
counts are unchanged by the upper partition. -/
private lemma partitionAbove_counts {α : Type} [LinearOrder α] (xs : List α) {pivot cutoff : α}
    (hp : pivot < cutoff) :
    let up := (xs.filter fun x ↦ decide (pivot < x)).reverse
    up.countP (fun x ↦ decide (cutoff < x)) = xs.countP (fun x ↦ decide (cutoff < x)) ∧
    up.countP (fun x ↦ decide (cutoff ≤ x)) = xs.countP (fun x ↦ decide (cutoff ≤ x)) := by
  -- Any occurrence counted at the cutoff is already strictly above the pivot.
  simp only [List.countP_reverse]
  constructor
  · refine countP_filter_of_imp _ _ _ fun x hx ↦ ?_
    exact decide_eq_true (hp.trans (of_decide_eq_true hx))
  · refine countP_filter_of_imp _ _ _ fun x hx ↦ ?_
    exact decide_eq_true (hp.trans_le (of_decide_eq_true hx))

/-- For a cutoff below the pivot, each upper count gains
all strict-upper and tied occurrences when transported to the full list. -/
private lemma partitionBelow_counts {α : Type} [LinearOrder α] (xs : List α) {pivot cutoff : α}
    (hp : cutoff < pivot) :
    let down := (xs.filter fun x ↦ decide (x < pivot)).reverse
    let offset := xs.countP (fun x ↦ decide (pivot ≤ x))
    xs.countP (fun x ↦ decide (cutoff < x)) =
      offset + down.countP (fun x ↦ decide (cutoff < x)) ∧
    xs.countP (fun x ↦ decide (cutoff ≤ x)) =
      offset + down.countP (fun x ↦ decide (cutoff ≤ x)) := by
  -- All strict-upper entries and ties at the pivot lie above the lower cutoff.
  simp only [List.countP_reverse, List.countP_le_eq_countP_lt_add_countP_eq xs pivot]
  have hoffset (test : α → Bool) (ht : ∀ x, pivot ≤ x → test x = true) :
      xs.countP test = xs.countP (fun x ↦ decide (pivot < x)) +
        xs.countP (fun x ↦ decide (x = pivot)) +
          (xs.filter fun x ↦ decide (x < pivot)).countP test := by
    have h := countP_partition xs pivot test
    have hup : (xs.filter fun x ↦ decide (pivot < x)).countP test =
        xs.countP (fun x ↦ decide (pivot < x)) := by
      exact (countP_filter_of_all xs test _ fun x hx ↦ ht x (le_of_lt (of_decide_eq_true hx))).trans
        List.countP_eq_length_filter.symm
    simp only [h, hup, ht pivot le_rfl, ite_true]
    ac_rfl
  exact ⟨hoffset _ (fun x hx ↦ decide_eq_true (hp.trans_le hx)),
    hoffset _ (fun x hx ↦ decide_eq_true (hp.le.trans hx))⟩

/-- A pivot that occurs in the list gives strictly smaller
strict partitions and a split of ranks into upper, tied, and lower intervals. -/
private lemma partitionLengths {α : Type} [LinearOrder α] (xs : List α) {p : α} (hp : p ∈ xs) :
    let up := (xs.filter fun x ↦ decide (p < x)).reverse
    let down := (xs.filter fun x ↦ decide (x < p)).reverse
    let ties := xs.countP (fun x ↦ decide (x = p))
    up.length + ties + down.length = xs.length ∧
      0 < ties ∧ up.length < xs.length ∧ down.length < xs.length := by
  -- Convert filter lengths to occurrence counts and use the pivot occurrence as a tie.
  simp only [List.length_reverse, ← List.countP_eq_length_filter]
  have h := countP_complement xs (· < p)
  simp only [not_lt, List.countP_le_eq_countP_lt_add_countP_eq xs p] at h
  have ht : 0 < xs.countP (fun x ↦ decide (x = p)) :=
    List.countP_pos_iff.mpr ⟨p, hp, decide_eq_true rfl⟩
  refine ⟨?_, ht, ?_, ?_⟩
  all_goals omega

/-- Select a zero-based descending rank by median of medians, also counting the elements
strictly above the returned cutoff. The initial recursion depth is the input length, since
both recursive subproblems have strictly fewer elements. -/
def selectDescending {α : Type} [Ord α] : ℕ → ℕ → List α → StateM ℕ (Option (α × ℕ))
  | 0, _, _ => pure none
  | _ + 1, _, [] => pure none
  | depth + 1, rank, values@(first :: _) => do
    let medians ← groupMedians values
    let pivot : Option α ← match medians with
      | [] => pure (some first)
      | _ => Option.map Prod.fst <$> selectDescending depth (medians.length / 2) medians
    match pivot with
    | none => pure none
    | some pivot =>
      let (above, below, ties) ← values.foldlM (partitionStep pivot) ([], [], 0)
      let strict := above.length
      if rank < strict then
        selectDescending depth rank above
      else if rank < strict + ties then
        pure (some (pivot, strict))
      else
        return (← selectDescending depth (rank - strict - ties) below).map
          (fun (cutoff, strictBelow) ↦ (cutoff, strict + ties + strictBelow))

/-- The main selection step recurses on the appropriate
strict bucket after a successful pivot computation. -/
private lemma selectDescending_run_cons {α : Type} [LinearOrder α]
    (depth rank c : ℕ) (first : α) (rest medians : List α) (groupCharge pivotCharge : ℕ)
    (pivot : α) (hp : ((match medians with
      | [] => pure (some first)
      | ms => Option.map Prod.fst <$> selectDescending depth (ms.length / 2) ms) :
        StateM ℕ (Option α)).run groupCharge = (some pivot, pivotCharge))
    (hg : (groupMedians (first :: rest)).run c = (medians, groupCharge)) :
    let xs := first :: rest
    let up := (xs.filter fun x ↦ decide (pivot < x)).reverse
    let down := (xs.filter fun x ↦ decide (x < pivot)).reverse
    let ties := xs.countP (fun x ↦ decide (x = pivot))
    let charge := pivotCharge + xs.length
    (selectDescending (depth + 1) rank xs).run c =
      if rank < up.length then (selectDescending depth rank up).run charge
      else if rank < up.length + ties then (some (pivot, up.length), charge)
      else
        let result := (selectDescending depth (rank - up.length - ties) down).run charge
        (result.1.map (fun (q, strict) ↦ (q, up.length + ties + strict)), result.2) := by
  -- Normalize only the sequencing and the partition; leave recursive calls opaque.
  cases medians with
  | nil =>
    have he : (some first, groupCharge) = (some pivot, pivotCharge) := hp
    cases he
    simp only [selectDescending, stateRun_bind, hg, partitionFold_run, List.append_nil, Nat.zero_add,
      stateRun_pure]
    split
    · rfl
    · split
      · rfl
      · rfl
  | cons m ms =>
    have he : (Option.map Prod.fst <$> selectDescending depth ((m :: ms).length / 2) (m :: ms)).run
        groupCharge = (some pivot, pivotCharge) := hp
    simp only [selectDescending, stateRun_bind, hg, he, partitionFold_run, List.append_nil,
      Nat.zero_add]
    split
    · rfl
    · split
      · rfl
      · rfl

/-- The balanced pivot pays for the two recursive calls
and the nonrecursive comparisons in the linear budget. -/
private lemma selectionBudget {α : Type} [LinearOrder α] (xs : List α) {pivot : α}
    (hp : pivot ∈ xs)
    (hlo : 3 * ((xs.length / 5 + 1) / 2) ≤ xs.countP (fun x ↦ decide (x ≤ pivot)))
    (hhi : 3 * ((xs.length / 5 + 1) / 2) ≤ xs.countP (fun x ↦ decide (pivot ≤ x)))
    {bucket : ℕ}
    (hb : bucket ≤ max (xs.countP (fun x ↦ decide (pivot < x)))
      (xs.countP (fun x ↦ decide (x < pivot)))) :
    60 * (xs.length / 5) + 10 * (xs.length / 5) + xs.length + 60 * bucket ≤ 60 * xs.length := by
  -- A short input loses the pivot itself; otherwise the median sample eliminates three per group.
  have hl := countP_complement xs (pivot < ·)
  have hr := countP_complement xs (· < pivot)
  simp only [not_lt] at hl hr
  obtain ⟨_, _, hup, hdown⟩ := partitionLengths xs hp
  simp only [List.length_reverse, ← List.countP_eq_length_filter] at hup hdown
  rcases le_or_gt (xs.countP (fun x ↦ decide (pivot < x)))
    (xs.countP (fun x ↦ decide (x < pivot))) with h | h
  · rw [max_eq_right h] at hb
    by_cases hshort : xs.length / 5 = 0
    · omega
    · omega
  · rw [max_eq_left h.le] at hb
    by_cases hshort : xs.length / 5 = 0
    · omega
    · omega

/-- Selecting a valid descending rank returns an input
cutoff with its exact strict upper count, in linear charged time. -/
lemma selectDescending_spec {α : Type} [LinearOrder α]
    (fuel rank : ℕ) (xs : List α) (c : ℕ) (hrank : rank < xs.length) (hfuel : xs.length ≤ fuel) :
    ∃ pivot strict charge, (selectDescending fuel rank xs).run c = (some (pivot, strict), charge) ∧
      pivot ∈ xs ∧ strict = xs.countP (fun x ↦ decide (pivot < x)) ∧
      strict ≤ rank ∧ rank < xs.countP (fun x ↦ decide (pivot ≤ x)) ∧
      charge ≤ c + 60 * xs.length := by
  induction fuel generalizing rank xs c with
  | zero => omega
  | succ depth ih =>
    -- First certify the chosen pivot, using the induction hypothesis on the median sample.
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ hrank)
    | cons first rest =>
      let input := first :: rest
      obtain ⟨hlen, hmem, hgroupCost, hcounts⟩ := groupMedians_spec input c
      let grouped := (groupMedians input).run c
      have hpivot : ∃ pivot pivotCharge,
          ((match grouped.1 with
            | [] => pure (some first)
            | ms => Option.map Prod.fst <$> selectDescending depth (ms.length / 2) ms) :
              StateM ℕ (Option α)).run grouped.2 = (some pivot, pivotCharge) ∧
          pivot ∈ input ∧ pivotCharge ≤ c + 10 * (input.length / 5) + 60 * (input.length / 5) ∧
          3 * ((input.length / 5 + 1) / 2) ≤ input.countP (fun x ↦ decide (x ≤ pivot)) ∧
          3 * ((input.length / 5 + 1) / 2) ≤ input.countP (fun x ↦ decide (pivot ≤ x)) := by
        change grouped.1.length = input.length / 5 at hlen
        cases hms : grouped.1 with
        | nil =>
          have hshort : input.length / 5 = 0 := by simpa only [hms, List.length_nil] using hlen.symm
          refine ⟨first, grouped.2, rfl, List.mem_cons_self, ?_, ?_, ?_⟩
          · exact hgroupCost.trans (Nat.le_add_right _ _)
          · rw [hshort]
            exact Nat.zero_le _
          · rw [hshort]
            exact Nat.zero_le _
        | cons m ms =>
          let sample := m :: ms
          have hsample : sample.length = input.length / 5 := by
            simpa only [hms] using hlen
          have hinput : input.length ≤ depth + 1 := hfuel
          have hpositive : 0 < sample.length := Nat.succ_pos _
          have hhalf : sample.length / 2 < sample.length := by omega
          have hdepth : sample.length ≤ depth := by omega
          obtain ⟨p, q, charge, hrun, hp, hq, hr, hs, hc⟩ :=
            ih (sample.length / 2) sample grouped.2 hhalf hdepth
          have hp' : p ∈ grouped.1 := by simpa only [hms] using hp
          have hrun' : (Option.map Prod.fst <$> selectDescending depth (sample.length / 2) sample).run
              grouped.2 = (some p, charge) := by
            rw [StateT.run_map, hrun]
            rfl
          have hcharge : charge ≤ c + 10 * (input.length / 5) + 60 * (input.length / 5) := by
            have hg : grouped.2 ≤ c + 10 * (input.length / 5) := hgroupCost
            omega
          have hlow := countP_complement sample (p < ·)
          simp only [not_lt] at hlow
          have hweaklo : (input.length / 5 + 1) / 2 ≤
              sample.countP (fun x ↦ decide (x ≤ p)) := by omega
          have hweakhi : (input.length / 5 + 1) / 2 ≤
              sample.countP (fun x ↦ decide (p ≤ x)) := by omega
          have hcountlo := (hcounts p).1
          have hcounthi := (hcounts p).2
          change 3 * grouped.1.countP _ ≤ _ at hcountlo hcounthi
          rw [hms] at hcountlo hcounthi
          refine ⟨p, charge, hrun', hmem p hp', hcharge, ?_, ?_⟩
          · exact (Nat.mul_le_mul_left 3 hweaklo).trans hcountlo
          · exact (Nat.mul_le_mul_left 3 hweakhi).trans hcounthi
      obtain ⟨p, pivotCharge, hpRun, hp, hc, hlo, hhi⟩ := hpivot
      have hrun := selectDescending_run_cons depth rank c first rest grouped.1 grouped.2 pivotCharge p
        hpRun (Prod.eta _).symm
      let up := (input.filter fun x ↦ decide (p < x)).reverse
      let down := (input.filter fun x ↦ decide (x < p)).reverse
      let ties := input.countP (fun x ↦ decide (x = p))
      let charge := pivotCharge + input.length
      have hupLen : up.length = input.countP (fun x ↦ decide (p < x)) := by
        simp only [up, List.length_reverse, List.countP_eq_length_filter]
      have hdownLen : down.length = input.countP (fun x ↦ decide (x < p)) := by
        simp only [down, List.length_reverse, List.countP_eq_length_filter]
      have hoffset : input.countP (fun x ↦ decide (p ≤ x)) = up.length + ties := by
        rw [List.countP_le_eq_countP_lt_add_countP_eq input p, ← hupLen]
      have htotal : up.length + ties + down.length = input.length := (partitionLengths input hp).1
      have hup : up.length ≤ depth := by
        have hh := (partitionLengths input hp).2.2.1
        have hh' : up.length < input.length := hh
        have hhf : input.length ≤ depth + 1 := hfuel
        omega
      have hdown : down.length ≤ depth := by
        have hh : down.length < input.length := (partitionLengths input hp).2.2.2
        have hhf : input.length ≤ depth + 1 := hfuel
        omega
      have hbudget (bucket : ℕ) (hb : bucket ≤ max up.length down.length) :
          charge + 60 * bucket ≤ c + 60 * input.length := by
        rw [hupLen, hdownLen] at hb
        have hsum := selectionBudget input hp hlo hhi hb
        dsimp only [charge]
        omega
      -- The returned cutoff is in the selected bucket, which determines the global rank offset.
      rw [hrun]
      by_cases hra : rank < up.length
      · rw [ite_eq_left hra]
        obtain ⟨q, strict, final, hrec, hq, hs, hr, hw, hcost⟩ := ih rank up charge hra hup
        have hq' := List.mem_filter.mp (List.mem_reverse.mp hq)
        obtain ⟨hsame, hweak⟩ := partitionAbove_counts input (of_decide_eq_true hq'.2)
        refine ⟨q, strict, final, hrec, hq'.1, hs.trans hsame, hr, ?_, ?_⟩
        · rwa [← hweak]
        · exact hcost.trans (hbudget _ (le_max_left _ _))
      · rw [ite_eq_right hra]
        by_cases hrt : rank < up.length + ties
        · rw [ite_eq_left hrt]
          refine ⟨p, up.length, charge, rfl, hp, hupLen, Nat.le_of_not_gt hra, ?_, ?_⟩
          · exact hrt.trans_eq hoffset.symm
          · simpa only [Nat.mul_zero, Nat.add_zero] using hbudget 0 (Nat.zero_le _)
        · rw [ite_eq_right hrt]
          have hrank' : rank < input.length := hrank
          have hrd : rank - up.length - ties < down.length := by omega
          obtain ⟨q, strict, final, hrec, hq, hs, hr, hw, hcost⟩ :=
            ih (rank - up.length - ties) down charge hrd hdown
          have hq' := List.mem_filter.mp (List.mem_reverse.mp hq)
          obtain ⟨hsame, hweak⟩ := partitionBelow_counts input (of_decide_eq_true hq'.2)
          refine ⟨q, up.length + ties + strict, final, ?_, hq'.1, ?_, ?_, ?_, ?_⟩
          · exact congrArg (fun result : Option (α × ℕ) × ℕ ↦
              (result.1.map (fun (a, n) ↦ (a, up.length + ties + n)), result.2)) hrec
          · rw [hsame, hoffset, hs]
          · omega
          · have hw' : input.countP (fun x ↦ decide (q ≤ x)) =
                up.length + ties + down.countP (fun x ↦ decide (q ≤ x)) := by
              rw [hweak, hoffset]
            have hr' : rank < input.countP (fun x ↦ decide (q ≤ x)) := by omega
            exact hr'
          · exact hcost.trans (hbudget _ (le_max_right _ _))

end List.MedianOfMedians
