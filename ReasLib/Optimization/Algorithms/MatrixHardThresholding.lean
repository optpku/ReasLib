/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Operators.MatrixHardThresholding
import ReasLib.Data.List.MedianOfMedians
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Matrix hard thresholding by selection

The algorithm selects the magnitude cutoff for a budget of `s` matrix entries,
keeps every entry above it, and keeps just enough ties in row-major order to
fill the budget. All remaining entries are set to zero. For a feasible budget,
the result minimizes the squared Frobenius error among matrices with at most
`s` nonzero entries. The charged input reads, magnitude comparisons, and
output writes are bounded linearly in the number of entries.
-/

public section

namespace Matrix

open List.MedianOfMedians (compareCharged compareCharged_run selectDescending selectDescending_spec)

/-- The quota is consumed only at the cutoff. -/
private def tieQuotaAfter {α : Type} [DecidableEq α] (cutoff value : α) (remaining : ℕ) : ℕ :=
  if value = cutoff then remaining - 1 else remaining

/-- The mask keeps strict upper entries and spends its quota
on the earliest ties. -/
private def thresholdFlags {α : Type} [LinearOrder α] (cutoff : α) : ℕ → List α → List Bool
  | _, [] => []
  | remaining, value :: rest =>
    decide (cutoff < value ∨ value = cutoff ∧ 0 < remaining) ::
      thresholdFlags cutoff (tieQuotaAfter cutoff value remaining) rest

/-- The mask contains one flag per input occurrence. -/
private lemma thresholdFlags_length {α : Type} [LinearOrder α] (cutoff : α)
    (remaining : ℕ) (xs : List α) : (thresholdFlags cutoff remaining xs).length = xs.length := by
  -- Changing the quota at the head leaves the length invariant for the tail.
  induction xs generalizing remaining with
  | nil => rfl
  | cons value rest ih => simp only [thresholdFlags, List.length_cons, ih]

/-- The selected count is the strict count plus the number
of ties available up to the quota. -/
private lemma thresholdFlags_count {α : Type} [LinearOrder α] (cutoff : α)
    (remaining : ℕ) (xs : List α) :
    (thresholdFlags cutoff remaining xs).countP id =
      xs.countP (fun value ↦ decide (cutoff < value)) +
        min remaining (xs.countP (fun value ↦ decide (value = cutoff))) := by
  induction xs generalizing remaining with
  | nil =>
    -- There are no selected occurrences or ties in an empty input.
    simp only [thresholdFlags, List.countP_nil, Nat.min_zero, Nat.add_zero]
  | cons value rest ih =>
    -- A tie contributes once and decrements a positive quota, or is skipped at quota zero.
    rcases lt_trichotomy value cutoff with hlt | rfl | hgt
    · simp only [thresholdFlags, tieQuotaAfter, List.countP_cons, id_eq, decide_eq_true_eq,
        hlt.ne, not_lt_of_ge hlt.le, false_and, or_false, ite_false, Nat.add_zero, ih]
    · cases remaining with
      | zero =>
        simp only [thresholdFlags, tieQuotaAfter, List.countP_cons, id_eq, decide_eq_true_eq,
          lt_irrefl, true_and, false_or, ite_true, ite_false, Nat.zero_sub, Nat.zero_min,
          Nat.add_zero, ih]
      | succ remaining =>
        simp only [thresholdFlags, tieQuotaAfter, List.countP_cons, id_eq, decide_eq_true_eq,
          lt_irrefl, true_and, false_or, ite_true, ite_false, Nat.succ_pos, Nat.succ_sub_one,
          Nat.add_zero, ih]
        omega
    · simp only [thresholdFlags, tieQuotaAfter, List.countP_cons, id_eq, decide_eq_true_eq,
        hgt.ne', hgt, true_or, ite_true, ite_false, Nat.add_zero, ih]
      omega

/-- Selected entries are weakly above the cutoff,
and omitted entries are weakly below it. -/
private lemma thresholdFlags_order {α : Type} [LinearOrder α] (cutoff : α)
    (remaining : ℕ) (xs : List α) (index : ℕ) (value : α) (keep : Bool)
    (hv : xs[index]? = some value) (hk : (thresholdFlags cutoff remaining xs)[index]? = some keep) :
    if keep then cutoff ≤ value else value ≤ cutoff := by
  induction xs generalizing remaining index with
  | nil =>
    cases index
    all_goals contradiction
  | cons first rest ih =>
    cases index with
    | zero =>
      -- At the head, the flag is exactly the threshold test.
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst first
      simp only [thresholdFlags, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst keep
      by_cases ht : cutoff < value ∨ value = cutoff ∧ 0 < remaining
      · simp only [ht, decide_true, ite_true]
        rcases ht with h | ⟨rfl, _⟩
        · exact h.le
        · exact le_rfl
      · simp only [ht, decide_false, Bool.false_eq_true, ite_false]
        exact le_of_not_gt fun h ↦ ht (.inl h)
    | succ index =>
      -- Later flags use exactly the remaining quota after the head.
      exact ih _ index hv hk

/-- One mask step charges one comparison and one write. -/
private noncomputable def maskWrite (cutoff : ℝ) (acc : ℕ × Array ℝ)
    (entry : ℝ × ℝ) : StateM ℕ (ℕ × Array ℝ) := do
  let (remaining, output) := acc
  let (magnitude, value) := entry
  let order ← compareCharged magnitude cutoff
  _root_.modify (· + 1)
  match order with
  | .gt => return (remaining, output.push value)
  | .eq =>
    if 0 < remaining then
      return (remaining - 1, output.push value)
    else
      return (remaining, output.push 0)
  | .lt => return (remaining, output.push 0)

/-- The value written at one position agrees with its mask flag. -/
private lemma maskWrite_run (cutoff magnitude value : ℝ) (remaining : ℕ)
    (output : Array ℝ) (charge : ℕ) :
    (maskWrite cutoff (remaining, output) (magnitude, value)).run charge =
      ((tieQuotaAfter cutoff magnitude remaining,
        output.push (if cutoff < magnitude ∨ magnitude = cutoff ∧ 0 < remaining then value else 0)),
        charge + 2) := by
  have runBind {α β : Type} (step : StateM ℕ α) (next : α → StateM ℕ β) (c : ℕ) :
      (step >>= next).run c = (next (step.run c).1).run (step.run c).2 := rfl
  have runPure {α : Type} (value : α) (c : ℕ) :
      (pure value : StateM ℕ α).run c = (value, c) := rfl
  -- Match each charged comparison with the corresponding threshold branch.
  rcases lt_trichotomy magnitude cutoff with hlt | rfl | hgt
  · simp only [maskWrite, runBind, compareCharged_run, compare_lt_iff_lt.mpr hlt,
      runPure, tieQuotaAfter, hlt.ne, not_lt_of_ge hlt.le, false_and, or_false, ite_false]
    rfl
  · simp only [maskWrite, runBind, compareCharged_run, compare_eq_iff_eq.mpr rfl,
      StateT.run_modify, tieQuotaAfter, ite_true, lt_irrefl, true_and, false_or]
    cases remaining with
    | zero => rfl
    | succ remaining =>
      simp only [Nat.succ_pos, ite_true, runPure]
      rfl
  · simp only [maskWrite, runBind, compareCharged_run, compare_gt_iff_gt.mpr hgt,
      runPure, tieQuotaAfter, hgt.ne', hgt, true_or, ite_true, ite_false]
    rfl

/-- The mask scan appends exactly the flagged entries (with
zeros at the other positions), using two charged operations per input. -/
private lemma maskFold_spec (cutoff : ℝ) (entries : List (ℝ × ℝ)) (remaining : ℕ)
    (output : Array ℝ) (charge : ℕ) :
    let run := (entries.foldlM (maskWrite cutoff) (remaining, output)).run charge
    let flags := thresholdFlags cutoff remaining (entries.map Prod.fst)
    run.1.2.toList = output.toList ++ entries.zipWith
      (fun entry keep ↦ if keep then entry.2 else 0) flags ∧
      run.2 = charge + 2 * entries.length := by
  have runBind {α β : Type} (step : StateM ℕ α) (next : α → StateM ℕ β) (c : ℕ) :
      (step >>= next).run c = (next (step.run c).1).run (step.run c).2 := rfl
  have runPure {α : Type} (value : α) (c : ℕ) :
      (pure value : StateM ℕ α).run c = (value, c) := rfl
  induction entries generalizing remaining output charge with
  | nil =>
    -- An empty scan adds no values or charges.
    rw [List.foldlM_nil, runPure]
    simp only [List.zipWith_nil_left, List.append_nil, List.length_nil, Nat.mul_zero, Nat.add_zero,
      and_self]
  | cons entry rest ih =>
    -- Append one write and apply the invariant to the remainder of the same scan.
    obtain ⟨magnitude, value⟩ := entry
    simp only [List.foldlM_cons, runBind, maskWrite_run, List.map_cons, thresholdFlags,
      List.zipWith_cons_cons, decide_eq_true_eq]
    obtain ⟨hout, hcharge⟩ := ih (tieQuotaAfter cutoff magnitude remaining)
      (output.push (if cutoff < magnitude ∨ magnitude = cutoff ∧ 0 < remaining then value else 0))
      (charge + 2)
    constructor
    · simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using hout
    · rw [hcharge, List.length_cons]
      omega

/-- Reading a value and applying a pure map charges one unit. -/
private def readCharged {α β : Type} (f : α → β) (index : α) : StateM ℕ β := do
  _root_.modify (· + 1)
  return f index

/-- A charged read pass is ordinary list mapping with one
unit of charge per input occurrence. -/
private lemma readCharged_mapM_run {α β : Type} (f : α → β) (indices : List α) (charge : ℕ) :
    (indices.mapM (readCharged f)).run charge = (indices.map f, charge + indices.length) := by
  have runBind {α β : Type} (step : StateM ℕ α) (next : α → StateM ℕ β) (c : ℕ) :
      (step >>= next).run c = (next (step.run c).1).run (step.run c).2 := rfl
  have runPure {α : Type} (value : α) (c : ℕ) :
      (pure value : StateM ℕ α).run c = (value, c) := rfl
  induction indices generalizing charge with
  | nil =>
    -- There are no reads in the empty pass.
    rfl
  | cons first rest ih =>
    -- The first read increments the count passed to the remaining reads.
    have hread : (readCharged f first).run charge = (f first, charge + 1) := rfl
    simp only [List.mapM_cons, runBind, hread, ih, runPure, List.map_cons,
      List.length_cons, Nat.add_right_comm, Nat.add_assoc]

/-- The row-major input stores both the magnitude and value. -/
private noncomputable def magnitudeEntry {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ)
    (index : Fin (m * n)) : ℝ × ℝ :=
  let (row, col) := finProdFinEquiv.symm index
  let value := U row col
  (|value|, value)

/-- Row-major reading recovers the magnitude and value of
the corresponding matrix entry. -/
private lemma magnitudeEntry_apply {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ)
    (entry : Fin m × Fin n) : U.magnitudeEntry (finProdFinEquiv entry) =
      (|U entry.1 entry.2|, U entry.1 entry.2) := by
  -- Inverting the linear index gives the original coordinate pair.
  simp only [magnitudeEntry, Equiv.symm_apply_apply]

/-- A dense array is read as a matrix in row-major order. -/
private def ofRowMajorArray {m n : ℕ} (output : Array ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun row col ↦ output[(finProdFinEquiv (row, col)).val]?.getD 0

/-- Evaluation of a row-major array at a matrix coordinate. -/
private lemma ofRowMajorArray_apply {m n : ℕ} (output : Array ℝ)
    (entry : Fin m × Fin n) : ofRowMajorArray output entry.1 entry.2 =
      output[(finProdFinEquiv entry).val]?.getD 0 := by
  -- Both sides access the same row-major slot.
  rfl

/-- Compute one hard-thresholded matrix and its operation count. The unit-cost model charges
one unit per input fetch (including magnitude extraction), exact three-way magnitude comparison,
and dense output write. The mask scans entries in row-major order and keeps the first ties needed
to complete the budget. For budget zero the run writes zeros without reading the input. -/
noncomputable def hardThresholdingRun {m n : ℕ} (s : ℕ)
    (U : Matrix (Fin m) (Fin n) ℝ) : Option (Matrix (Fin m) (Fin n) ℝ) × ℕ :=
  let size := m * n
  let run : StateM ℕ (Option (Matrix (Fin m) (Fin n) ℝ)) := do
    if s = 0 then
      _root_.modify (· + size)
      return some (Matrix.ofRowMajorArray (Array.replicate size 0))
    if size < s then
      return none
    let entries ← (List.finRange size).mapM (readCharged U.magnitudeEntry)
    let selection ← selectDescending size (s - 1) (entries.map Prod.fst)
    match selection with
    | none => pure none
    | some (cutoff, strict) =>
      let (_, output) ← entries.foldlM (maskWrite cutoff) (s - strict, Array.emptyWithCapacity size)
      return some (Matrix.ofRowMajorArray output)
  run.run 0

/-- The number of flagged coordinates is the number of
true flags, counted with their positions rather than their values. -/
private lemma card_maskFlags (flags : List Bool) (size : ℕ) (hsize : flags.length = size) :
    (Finset.univ.filter (fun i : Fin size ↦ flags[i.val]?.getD false = true)).card =
      flags.countP id := by
  subst size
  induction flags with
  | nil => simp
  | cons flag rest ih =>
    simp only [List.length_cons, Fin.card_filter_univ_succ', Fin.val_zero, Fin.val_succ,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.countP_cons,
      id_eq, ih]
    exact Nat.add_comm _ _

/-- Reading a row-major entry list at a valid slot returns
the original entry at the corresponding matrix coordinate. -/
private lemma getElem?_rowMajorEntries {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ)
    (entry : Fin m × Fin n) :
    ((List.finRange (m * n)).map U.magnitudeEntry)[(finProdFinEquiv entry).val]? =
      some (|U entry.1 entry.2|, U entry.1 entry.2) := by
  -- Transport the array slot through `finRange` and invert the row-major equivalence.
  let index := finProdFinEquiv entry
  have hi : index.val < (List.finRange (m * n)).length := by
    simpa only [List.length_finRange] using index.isLt
  have hindex : (List.finRange (m * n))[index.val] = index := by
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, hindex, Option.map_some]
  exact congrArg some (U.magnitudeEntry_apply entry)

/-- The mask scan produces a top-entry mask with the count
given by its strict upper entries and available ties. -/
private lemma maskFold_topEntries {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ)
    (cutoff : ℝ) (quota charge : ℕ) :
    let entries := (List.finRange (m * n)).map U.magnitudeEntry
    let scores := entries.map Prod.fst
    let run := (entries.foldlM (maskWrite cutoff)
      (quota, Array.emptyWithCapacity (m * n))).run charge
    ∃ A : Finset (Fin m × Fin n),
      A.card = scores.countP (fun x ↦ decide (cutoff < x)) +
        min quota (scores.countP (fun x ↦ decide (x = cutoff))) ∧
      (∀ kept ∈ A, ∀ omitted ∉ A, |U omitted.1 omitted.2| ≤ |U kept.1 kept.2|) ∧
      ofRowMajorArray run.1.2 = U.maskEntries A ∧ run.2 = charge + 2 * (m * n) := by
  -- Use the pure flags for the support and the scan invariant for the array implementation.
  let entries := (List.finRange (m * n)).map U.magnitudeEntry
  let scores := entries.map Prod.fst
  let scan := (entries.foldlM (maskWrite cutoff)
    (quota, Array.emptyWithCapacity (m * n))).run charge
  let flags := thresholdFlags cutoff quota scores
  let chosen := Finset.univ.filter (fun i : Fin (m * n) ↦ flags[i.val]?.getD false = true)
  let A := chosen.map finProdFinEquiv.symm.toEmbedding
  have hlen : entries.length = m * n := by
    simp only [entries, List.length_map, List.length_finRange]
  have hscores : scores.length = m * n := (List.length_map ..).trans hlen
  have hflags : flags.length = m * n := (thresholdFlags_length _ _ _).trans hscores
  have hcard : A.card = flags.countP id := (Finset.card_map _).trans (card_maskFlags _ _ hflags)
  have hmem (entry : Fin m × Fin n) : entry ∈ A ↔
      flags[(finProdFinEquiv entry).val]?.getD false = true := by
    simp only [A, chosen, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter,
      Finset.mem_univ, true_and]
  obtain ⟨hwrite, hcharge⟩ :=
    maskFold_spec cutoff entries quota (Array.emptyWithCapacity (m * n)) charge
  have hpair (entry : Fin m × Fin n) :
      entries[(finProdFinEquiv entry).val]? = some (|U entry.1 entry.2|, U entry.1 entry.2) :=
    U.getElem?_rowMajorEntries entry
  have hslot (entry : Fin m × Fin n) : ∃ keep : Bool,
      flags[(finProdFinEquiv entry).val]? = some keep ∧ (entry ∈ A ↔ keep = true) ∧
        (if keep then cutoff ≤ |U entry.1 entry.2| else |U entry.1 entry.2| ≤ cutoff) := by
    -- Each valid index has a flag, and its magnitude lies on the indicated side of the cutoff.
    let index := finProdFinEquiv entry
    have hi : index.val < flags.length := hflags.symm ▸ index.isLt
    have hf : flags[index.val]? = some flags[index.val] := List.getElem?_eq_getElem hi
    have hscore : scores[index.val]? = some |U entry.1 entry.2| := by
      rw [List.getElem?_map, hpair entry]
      rfl
    refine ⟨flags[index.val], hf, ?_, thresholdFlags_order cutoff quota scores _ _ _ hscore hf⟩
    rw [hmem, hf, Option.getD_some]
  refine ⟨A, hcard.trans (thresholdFlags_count cutoff quota scores), ?_, ?_, ?_⟩
  · -- The cutoff separates every selected entry from every omitted entry.
    intro kept hkept omitted homitted
    obtain ⟨keep, _, hin, hupper⟩ := hslot kept
    obtain ⟨omittedFlag, _, hout, hlower⟩ := hslot omitted
    have htrue : keep = true := hin.mp hkept
    have hfalse : omittedFlag = false := Bool.eq_false_iff.mpr (fun h ↦ homitted (hout.mpr h))
    subst keep
    subst omittedFlag
    exact le_trans hlower hupper
  · -- The array contains exactly the values dictated by the flags.
    ext row col
    let entry := (row, col)
    let index := finProdFinEquiv entry
    obtain ⟨keep, hf, hm, _⟩ := hslot entry
    have hget : scan.1.2[index.val]? = some (if keep then U row col else 0) := by
      rw [← Array.getElem?_toList]
      have hlist : scan.1.2.toList =
          entries.zipWith (fun item flag ↦ if flag then item.2 else 0) flags := hwrite
      rw [hlist, List.getElem?_zipWith, hpair entry, hf]
    rw [ofRowMajorArray_apply _ entry, U.maskEntries_apply A entry, hget, Option.getD_some]
    cases keep with
    | false =>
      have ho : entry ∉ A := fun he ↦ Bool.noConfusion (hm.mp he)
      rw [Set.indicator_of_notMem ho]
      rfl
    | true =>
      rw [Set.indicator_of_mem (hm.mpr rfl)]
      rfl
  · exact hcharge.trans (congrArg (fun len ↦ charge + 2 * len) hlen)

/-- The run returns a top-entry mask on exactly `s`
coordinates and uses at most `63` charged operations per matrix entry. -/
private lemma hardThresholdingRun_maskSpec {m n : ℕ} (s : ℕ)
    (U : Matrix (Fin m) (Fin n) ℝ) (hs : s ≤ m * n) :
    ∃ A : Finset (Fin m × Fin n), A.card = s ∧
      (∀ kept ∈ A, ∀ omitted ∉ A, |U omitted.1 omitted.2| ≤ |U kept.1 kept.2|) ∧
      (hardThresholdingRun s U).1 = some (U.maskEntries A) ∧
      (hardThresholdingRun s U).2 ≤ 63 * (m * n) := by
  have runBind {α β : Type} (step : StateM ℕ α) (next : α → StateM ℕ β) (c : ℕ) :
      (step >>= next).run c = (next (step.run c).1).run (step.run c).2 := rfl
  have runPure {α : Type} (value : α) (c : ℕ) :
      (pure value : StateM ℕ α).run c = (value, c) := rfl
  by_cases hzero : s = 0
  · -- The zero-budget run writes a zero at every slot, including the empty-matrix case.
    subst s
    let output := Array.replicate (m * n) (0 : ℝ)
    have hrun : hardThresholdingRun 0 U = (some (ofRowMajorArray output), m * n) := by
      simp only [hardThresholdingRun, ite_true, runBind, StateT.run_modify,
        runPure, Nat.zero_add, output]
      rfl
    have hmask : ofRowMajorArray output = U.maskEntries ∅ := by
      ext row col
      let entry := (row, col)
      have hidx := (finProdFinEquiv entry).isLt
      rw [ofRowMajorArray_apply _ entry, U.maskEntries_apply ∅ entry]
      simp only [output, Array.getElem?_replicate, hidx, ite_true, Option.getD_some,
        Finset.coe_empty, Set.indicator_empty]
    rw [hrun, hmask]
    refine ⟨∅, Finset.card_empty, ?_, rfl, ?_⟩
    · intro kept hkept
      exact False.elim (Finset.notMem_empty kept hkept)
    · dsimp only [Prod.snd]
      omega
  · -- Select rank `s - 1` after the input read, then spend the exact remaining quota on ties.
    let size := m * n
    let entries := (List.finRange size).map U.magnitudeEntry
    let scores := entries.map Prod.fst
    have hlen : scores.length = size := by
      simp only [scores, entries, List.length_map, List.length_finRange]
    have hrank : s - 1 < scores.length := by
      rw [hlen]
      omega
    obtain ⟨cutoff, strict, selectionCharge, hselect, _, hstrict, hlow, hhigh, hcost⟩ :=
      selectDescending_spec size (s - 1) scores size hrank hlen.le
    let scan := (entries.foldlM (maskWrite cutoff)
      (s - strict, Array.emptyWithCapacity size)).run selectionCharge
    obtain ⟨A, hcard, htop, hmask, hwrite⟩ :=
      U.maskFold_topEntries cutoff (s - strict) selectionCharge
    have hread : ((List.finRange size).mapM (readCharged U.magnitudeEntry)).run 0 =
        (entries, size) := by
      rw [readCharged_mapM_run, List.length_finRange, Nat.zero_add]
    have hrun : hardThresholdingRun s U = (some (ofRowMajorArray scan.1.2), scan.2) := by
      have hvalid : ¬ m * n < s := not_lt_of_ge hs
      simp only [size, entries, scores] at hread hselect
      simp only [hardThresholdingRun, hzero, hvalid, ite_false, runBind, hread, hselect,
        runPure]
      rfl
    have hties : s - strict ≤ scores.countP (fun x ↦ decide (x = cutoff)) := by
      rw [List.countP_le_eq_countP_lt_add_countP_eq scores cutoff, ← hstrict] at hhigh
      omega
    have hcard' : A.card = s := by
      have hcount : A.card = scores.countP (fun x ↦ decide (cutoff < x)) +
          min (s - strict) (scores.countP (fun x ↦ decide (x = cutoff))) := hcard
      rw [← hstrict, min_eq_left hties] at hcount
      omega
    have hmasked : ofRowMajorArray scan.1.2 = U.maskEntries A := hmask
    have htotal : scan.2 = selectionCharge + 2 * size := hwrite
    rw [hrun, hmasked, htotal]
    refine ⟨A, hcard', htop, rfl, ?_⟩
    rw [hlen] at hcost
    have hbound : selectionCharge + 2 * size ≤ 63 * size := by omega
    exact hbound

/-- The selection-and-masking run returns one minimizer and
uses at most `C * (m * n) + K` charged operations, uniformly in the dimensions, budget,
and input matrix. -/
theorem hardThresholdingRun_spec :
    ∃ C K : ℕ, ∀ {m n : ℕ} (s : ℕ) (U : Matrix (Fin m) (Fin n) ℝ), s ≤ m * n →
      let result := hardThresholdingRun s U
      (∃ V ∈ hardThresholding s U, result.1 = some V) ∧ result.2 ≤ C * (m * n) + K := by
  -- The run produces a top-entry mask; the characterization makes it a minimizer.
  refine ⟨63, 0, ?_⟩
  intro m n s U hs
  obtain ⟨A, hcard, htop, houtput, hcost⟩ := hardThresholdingRun_maskSpec s U hs
  have hsize : s ≤ Fintype.card (Fin m × Fin n) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hs
  have hmin : U.maskEntries A ∈ hardThresholding s U :=
    (mem_hardThresholding_iff_topEntries s U _ hsize).mpr ⟨A, hcard, htop, U.maskEntries_apply A⟩
  exact ⟨⟨_, hmin, houtput⟩, hcost⟩

end Matrix
