/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational LDL factorization on paired coordinates

This module orders the paired history coordinates and computes an LDL
factorization over the rationals. The pivot and lower-column recurrences
let explicit tables certify the computed factors. For a symmetric matrix,
positive pivots yield positive semidefiniteness by writing the quadratic
form as a weighted sum of squares.
-/

@[expose] public section

open scoped BigOperators

namespace ADMM.FiniteMemory.Reconstruction

universe u

/-- Rank a paired history coordinate in row-major scalar order. -/
def coordinateRank {k : ℕ} (i : Fin k × Fin 2) : ℕ := 2 * i.1 + i.2

/-- Paired coordinates are ranked in the scalar order `η₀, w₀, η₁, w₁, …`. -/
theorem coordinateRank_apply {k : ℕ} (i : Fin k × Fin 2) :
    coordinateRank i = 2 * i.1 + i.2 := by
  -- The scalar rank is defined in row-major order.
  rfl

/-- Decode rational rows into a rectangular matrix indexed by paired coordinates.
A missing row or a missing entry contributes zero. -/
def pairedMatrixOfRows {r s : ℕ} (values : List (List ℚ)) :
    Matrix (Fin r × Fin 2) (Fin s × Fin 2) ℚ :=
  Matrix.of fun i j ↦ (values.getD (coordinateRank i) []).getD (coordinateRank j) 0

/-- An entry is the nested row and column lookup at the respective coordinate ranks,
with an empty row and zero as the defaults. -/
theorem pairedMatrixOfRows_apply {r s : ℕ} (values : List (List ℚ))
    (i : Fin r × Fin 2) (j : Fin s × Fin 2) :
    pairedMatrixOfRows values i j =
      (values.getD (coordinateRank i) []).getD (coordinateRank j) 0 := by
  rfl

/-- Decode rational rows into a matrix with paired row coordinates and two scalar columns.
A missing row or a missing entry contributes zero. -/
def pairedTwoColumnMatrixOfRows {r : ℕ} (values : List (List ℚ)) :
    Matrix (Fin r × Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ (values.getD (coordinateRank i) []).getD j.val 0

/-- An entry looks up the row at the paired coordinate rank and the column at its scalar index,
with an empty row and zero as the defaults. -/
theorem pairedTwoColumnMatrixOfRows_apply {r : ℕ} (values : List (List ℚ))
    (i : Fin r × Fin 2) (j : Fin 2) :
    pairedTwoColumnMatrixOfRows values i j =
      (values.getD (coordinateRank i) []).getD j.val 0 := by
  rfl

/-- An explicit lower factor and pivot vector produced by unpivoted exact `LDLᵀ`. -/
structure LDL (k : ℕ) where
  lower : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ
  pivot : Fin k × Fin 2 → ℚ

/-- Enumerate paired coordinates in row-major order. -/
def coordinateList (k : ℕ) : List (Fin k × Fin 2) :=
  (List.finRange k).flatMap fun i ↦ (List.finRange 2).map fun j ↦ (i, j)

/-- The row-major coordinate list has exactly `2 * k` entries. -/
theorem coordinateList_length (k : ℕ) : (coordinateList k).length = 2 * k := by
  -- Each of the `k` outer coordinates contributes the two scalar coordinates.
  simp [coordinateList, Nat.mul_comm]

/-- Perform one column update in the exact unpivoted `LDLᵀ` recurrence. -/
def ldlStep {k : ℕ} (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (s : LDL k) (i : Fin k × Fin 2) : LDL k :=
  let d := K i i - ∑ h : Fin k × Fin 2,
    if coordinateRank h < coordinateRank i then s.lower i h ^ 2 * s.pivot h else 0
  { lower := fun j h ↦
      if h = i then
        if j = i then 1
        else if coordinateRank i < coordinateRank j then
          (K j i - ∑ r : Fin k × Fin 2,
            if coordinateRank r < coordinateRank i then
              s.lower j r * s.lower i r * s.pivot r else 0) / d
        else s.lower j h
      else s.lower j h
    pivot := Function.update s.pivot i d }

/-- The updated pivot is the exact diagonal recurrence at the selected coordinate. -/
theorem ldlStep_pivot {k : ℕ} (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (s : LDL k) (i : Fin k × Fin 2) :
    (ldlStep K s i).pivot i = K i i - ∑ h : Fin k × Fin 2,
      if coordinateRank h < coordinateRank i then s.lower i h ^ 2 * s.pivot h else 0 := by
  -- The selected pivot is updated to the displayed Schur-complement recurrence.
  simp [ldlStep]

/-- Updating a different column preserves every entry of the selected lower-factor column. -/
private lemma ldlStep_lower_of_ne {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (s : LDL k)
    (q j i : Fin k × Fin 2) (hqi : q ≠ i) :
    (ldlStep K s q).lower j i = s.lower j i := by
  -- The step changes only the column indexed by its selected coordinate.
  simp [ldlStep, Ne.symm hqi]

/-- Folding updates outside a column leaves that lower-factor column unchanged. -/
private lemma ldlFold_lower_of_not_mem {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (xs : List (Fin k × Fin 2)) (s : LDL k) (j i : Fin k × Fin 2)
    (hi : i ∉ xs) :
    (xs.foldl (ldlStep K) s).lower j i = s.lower j i := by
  -- Induct through the fold; each selected coordinate differs from the protected column.
  induction xs generalizing s with
  | nil => rfl
  | cons q xs inductionHypothesis =>
      simp only [List.foldl_cons]
      rw [inductionHypothesis]
      · exact ldlStep_lower_of_ne K s q j i (fun h ↦ hi (by simp [h]))
      · intro hmem
        exact hi (by simp [hmem])

/-- A no-duplicate fold sets every processed lower-factor diagonal entry to one. -/
private lemma ldlFold_lower_self_of_mem {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (xs : List (Fin k × Fin 2)) (s : LDL k) (i : Fin k × Fin 2)
    (hi : i ∈ xs) (nodup : xs.Nodup) :
    (xs.foldl (ldlStep K) s).lower i i = 1 := by
  -- Process the first occurrence of the coordinate and preserve its column thereafter.
  induction xs generalizing s with
  | nil => simp at hi
  | cons q xs inductionHypothesis =>
      simp only [List.foldl_cons]
      have nodup_tail : xs.Nodup := (List.nodup_cons.mp nodup).2
      rcases List.mem_cons.mp hi with rfl | hi_tail
      · rw [ldlFold_lower_of_not_mem K xs (ldlStep K s i) i i
          (List.nodup_cons.mp nodup).1]
        · simp [ldlStep]
      · exact inductionHypothesis (ldlStep K s q) hi_tail nodup_tail

/-- Every paired coordinate occurs in the canonical row-major enumeration. -/
private lemma mem_coordinateList {k : ℕ} (i : Fin k × Fin 2) :
    i ∈ coordinateList k := by
  -- Both components occur in their finite ranges.
  rcases i with ⟨i, j⟩
  simp [coordinateList]

/-- The canonical row-major coordinate enumeration has no repetitions. -/
private lemma coordinateList_nodup (k : ℕ) : (coordinateList k).Nodup := by
  -- Distinct outer coordinates give disjoint rows, and each row lists distinct scalar indices.
  apply (List.nodup_flatMap).2
  constructor
  · intro i hi
    exact (List.nodup_finRange 2).map (fun _ _ h ↦ (Prod.mk.inj h).2)
  · have rows_pairwise : ∀ xs : List (Fin k), xs.Nodup →
        xs.Pairwise (Function.onFun List.Disjoint
          fun i ↦ (List.finRange 2).map fun j ↦ (i, j)) := by
      intro xs nodup
      induction xs with
      | nil => simp
      | cons i xs inductionHypothesis =>
          rw [List.pairwise_cons]
          constructor
          · intro j hj
            apply List.disjoint_left.mpr
            intro p hip hjp
            rcases List.mem_map.mp hip with ⟨a, ha, rfl⟩
            rcases List.mem_map.mp hjp with ⟨b, hb, hab⟩
            have hij : i ≠ j := fun h ↦ (List.nodup_cons.mp nodup).1 (h ▸ hj)
            exact hij (Prod.mk.inj hab).1.symm
          · exact inductionHypothesis (List.nodup_cons.mp nodup).2
    exact rows_pairwise (List.finRange k) (List.nodup_finRange k)

/-- An injective map preserves the index of an element in a list. -/
private lemma idxOf_map_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f) (l : List α) (x : α) (hx : x ∈ l) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  -- Peel the list; injectivity preserves the equality test used by `idxOf`.
  induction l with
  | nil => simp at hx
  | cons a l inductionHypothesis =>
      by_cases hax : a = x
      · subst hax
        simp
      · have hxl : x ∈ l := by
          rcases List.mem_cons.mp hx with h | h
          · exact False.elim (hax h.symm)
          · exact h
        have hfa : f a ≠ f x := fun h ↦ hax (hf h)
        simp only [List.map_cons, List.idxOf_cons_ne _ hfa, List.idxOf_cons_ne _ hax]
        rw [inductionHypothesis hxl]

/-- The row-major list index agrees with the scalar rank of every coordinate. -/
private lemma coordinateList_idxOf (k : ℕ) (i : Fin k × Fin 2) :
    (coordinateList k).idxOf i = coordinateRank i := by
  induction k with
  | zero => exact Fin.elim0 i.1
  | succ k inductionHypothesis =>
      rcases i with ⟨i, j⟩
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · fin_cases j <;> simp [coordinateList, coordinateRank, List.finRange_succ]
      · let f : (Fin k × Fin 2) → (Fin (k + 1) × Fin 2) :=
          fun p ↦ (p.1.succ, p.2)
        have hf : Function.Injective f := by
          intro p q h
          apply Prod.ext
          · apply Fin.ext
            exact Nat.succ.inj (by simpa [Fin.succ] using congrArg Fin.val (Prod.mk.inj h).1)
          · exact (Prod.mk.inj h).2
        have hmap : ∀ xs : List (Fin k),
            ((xs.map Fin.succ).flatMap
                (fun i ↦ [(i, (0 : Fin 2)), (i, (1 : Fin 2))])) =
              (xs.flatMap (fun i ↦ [(i, (0 : Fin 2)), (i, (1 : Fin 2))])).map f := by
          intro xs
          induction xs with
          | nil => simp
          | cons a xs inductionHypothesis =>
              simp only [List.map_cons, List.flatMap_cons]
              rw [inductionHypothesis]
              rfl
        have hcoord : coordinateList (k + 1) =
            [(0, (0 : Fin 2)), (0, (1 : Fin 2))] ++ (coordinateList k).map f := by
          change (List.finRange (k + 1)).flatMap
              (fun i ↦ [(i, (0 : Fin 2)), (i, (1 : Fin 2))]) =
            [(0, (0 : Fin 2)), (0, (1 : Fin 2))] ++
              ((List.finRange k).flatMap
                (fun i ↦ [(i, (0 : Fin 2)), (i, (1 : Fin 2))])).map f
          rw [List.finRange_succ]
          simp only [List.flatMap_cons]
          rw [hmap]
        rw [hcoord]
        have hnot : (i.succ, j) ∉ [(0, (0 : Fin 2)), (0, (1 : Fin 2))] := by
          simp
        rw [List.idxOf_append_of_notMem hnot]
        change [(0, (0 : Fin 2)), (0, (1 : Fin 2))].length +
          (List.map f (coordinateList k)).idxOf (f (i, j)) = coordinateRank (i.succ, j)
        have hidx : (List.map f (coordinateList k)).idxOf (f (i, j)) =
            (coordinateList k).idxOf (i, j) :=
          idxOf_map_injective f hf (coordinateList k) (i, j) (mem_coordinateList (i, j))
        rw [hidx]
        rw [inductionHypothesis (i, j)]
        simp [coordinateRank]
        omega

/-- Row-major prefixes contain exactly the coordinates below their scalar rank bound. -/
private lemma coordinateList_rank_spec {k n : ℕ} (i : Fin k × Fin 2) :
    i ∈ (coordinateList k).take n ↔ coordinateRank i < n := by
  -- The generic prefix/index theorem reduces membership to the explicit rank formula.
  rw [List.mem_take_iff_idxOf_lt (mem_coordinateList i), coordinateList_idxOf]

/-- In a list without repetitions, an element of a suffix cannot occur before the
suffix's starting index. -/
private lemma idxOf_le_of_mem_drop {α : Type*} [BEq α] [LawfulBEq α]
    (xs : List α) (x : α) (n : ℕ) (nodup : xs.Nodup) (hx : x ∈ xs.drop n) :
    n ≤ xs.idxOf x := by
  -- Remove one list entry and one suffix offset at a time, using nodupness at the head.
  induction xs generalizing n with
  | nil => simp at hx
  | cons a xs inductionHypothesis =>
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
          have hxTail : x ∈ xs.drop n := hx
          have hxXs : x ∈ xs := List.mem_of_mem_drop hxTail
          have hax : a ≠ x := by
            intro h
            subst h
            exact (List.nodup_cons.mp nodup).1 hxXs
          have hindex := inductionHypothesis n (List.nodup_cons.mp nodup).2 hxTail
          simp only [List.idxOf_cons_ne _ hax]
          omega

/-- The scalar row-major rank determines a paired coordinate uniquely. -/
private lemma coordinateRank_injective {k : ℕ} :
    Function.Injective (@coordinateRank k) := by
  -- The rank equation recovers the quotient and remainder on division by two.
  intro i j hij
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  change 2 * i.val + a.val = 2 * j.val + b.val at hij
  have first : i.val = j.val := by omega
  have second : a.val = b.val := by omega
  exact Prod.ext (Fin.ext first) (Fin.ext second)

/-- Dropping the row-major list at a coordinate's rank exposes that coordinate as the head. -/
private lemma coordinateList_drop_rank {k : ℕ} (i : Fin k × Fin 2) :
    (coordinateList k).drop (coordinateRank i) =
      i :: (coordinateList k).drop (coordinateRank i + 1) := by
  -- The explicit rank is the coordinate's `idxOf`, so the generic drop decomposition applies.
  have hidx : (coordinateList k).idxOf i < (coordinateList k).length :=
    List.idxOf_lt_length_iff.mpr (mem_coordinateList i)
  have hrank : coordinateRank i < (coordinateList k).length := by
    simpa only [coordinateList_idxOf] using hidx
  have hentry : (coordinateList k)[coordinateRank i] = i := by
    simpa only [coordinateList_idxOf] using List.getElem_idxOf hidx
  calc
    (coordinateList k).drop (coordinateRank i) =
        (coordinateList k)[coordinateRank i] ::
          (coordinateList k).drop (coordinateRank i + 1) :=
      List.cons_getElem_drop_succ.symm
    _ = i :: (coordinateList k).drop (coordinateRank i + 1) := by rw [hentry]

/-- A coordinate does not reappear after its unique row-major occurrence. -/
private lemma coordinateList_not_mem_drop_succ {k : ℕ} (i : Fin k × Fin 2) :
    i ∉ (coordinateList k).drop (coordinateRank i + 1) := by
  -- A suffix member has index at least the suffix offset, contradicting the explicit index.
  intro hmem
  have hindex := idxOf_le_of_mem_drop (coordinateList k) i (coordinateRank i + 1)
    (coordinateList_nodup k) hmem
  rw [coordinateList_idxOf] at hindex
  omega

/-- A fold that does not select coordinate `i` leaves its pivot unchanged. -/
private lemma ldlFold_pivot_of_not_mem {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (xs : List (Fin k × Fin 2)) (s : LDL k) (i : Fin k × Fin 2)
    (hi : i ∉ xs) :
    (xs.foldl (ldlStep K) s).pivot i = s.pivot i := by
  -- Each fold step updates only its selected pivot, so a protected coordinate is unchanged.
  induction xs generalizing s with
  | nil => rfl
  | cons q xs inductionHypothesis =>
      simp only [List.foldl_cons]
      rw [inductionHypothesis]
      · have hqi : q ≠ i := fun h ↦ hi (by simp [h])
        have hiq : i ≠ q := Ne.symm hqi
        simp [ldlStep, Function.update, hiq]
      · intro hmem
        exact hi (by simp [hmem])

/-- Compute the exact unpivoted `LDLᵀ` recurrence by a finite row-major fold. -/
def ldl {k : ℕ} (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) : LDL k :=
  (coordinateList k).foldl (ldlStep K) { lower := 0, pivot := 0 }

/-- The row-major prefix fold agrees with the completed LDL state on all lower-rank columns
and pivots. -/
private lemma ldlPrefixInvariant {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (i : Fin k × Fin 2) :
    let pre := (coordinateList k).take (coordinateRank i)
    let state := pre.foldl (ldlStep K) { lower := 0, pivot := 0 }
    i ∉ pre ∧
      ∀ h, coordinateRank h < coordinateRank i →
        state.pivot h = (ldl K).pivot h ∧
          ∀ j, state.lower j h = (ldl K).lower j h := by
  -- Split the completed fold into the rank prefix and its suffix.
  let pre := (coordinateList k).take (coordinateRank i)
  let state := pre.foldl (ldlStep K) { lower := 0, pivot := 0 }
  have splitFold :
      (coordinateList k).foldl (ldlStep K) { lower := 0, pivot := 0 } =
        ((coordinateList k).drop (coordinateRank i)).foldl (ldlStep K) state := by
    rw [← List.foldl_append]
    exact congrArg (fun xs ↦ xs.foldl (ldlStep K) { lower := 0, pivot := 0 })
      (List.take_append_drop (coordinateRank i) (coordinateList k)).symm
  have iNotMem : i ∉ pre := by
    rw [coordinateList_rank_spec]
    exact Nat.lt_irrefl _
  refine ⟨iNotMem, ?_⟩
  intro h hrank
  have hNotMem : h ∉ (coordinateList k).drop (coordinateRank i) := by
    intro hmem
    have hindex := idxOf_le_of_mem_drop (coordinateList k) h (coordinateRank i)
      (coordinateList_nodup k) hmem
    rw [coordinateList_idxOf] at hindex
    omega
  constructor
  · -- Later suffix updates do not change an already-computed pivot.
    have stable := ldlFold_pivot_of_not_mem K
      ((coordinateList k).drop (coordinateRank i)) state h hNotMem
    rw [ldl, splitFold]
    exact stable.symm
  · intro j
    -- Later suffix updates likewise preserve the whole earlier lower-factor column.
    have stable := ldlFold_lower_of_not_mem K
      ((coordinateList k).drop (coordinateRank i)) state j h hNotMem
    rw [ldl, splitFold]
    exact stable.symm

/-- The completed LDL state is the strict suffix fold starting from the update at a
chosen row-major coordinate. -/
private lemma ldl_eq_fold_after_coordinate {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (i : Fin k × Fin 2) :
    ldl K =
      ((coordinateList k).drop (coordinateRank i + 1)).foldl (ldlStep K)
        (ldlStep K
          (((coordinateList k).take (coordinateRank i)).foldl (ldlStep K)
            { lower := 0, pivot := 0 }) i) := by
  -- Decompose the enumeration into the strict prefix, the selected coordinate, and the suffix.
  have split : coordinateList k =
      (coordinateList k).take (coordinateRank i) ++
        i :: (coordinateList k).drop (coordinateRank i + 1) := by
    rw [← coordinateList_drop_rank i]
    exact (List.take_append_drop (coordinateRank i) (coordinateList k)).symm
  calc
    ldl K = (coordinateList k).foldl (ldlStep K) { lower := 0, pivot := 0 } := rfl
    _ = ((coordinateList k).take (coordinateRank i) ++
          i :: (coordinateList k).drop (coordinateRank i + 1)).foldl (ldlStep K)
          { lower := 0, pivot := 0 } :=
      congrArg (fun xs ↦ xs.foldl (ldlStep K) { lower := 0, pivot := 0 }) split
    _ = ((coordinateList k).drop (coordinateRank i + 1)).foldl (ldlStep K)
          (ldlStep K
            (((coordinateList k).take (coordinateRank i)).foldl (ldlStep K)
              { lower := 0, pivot := 0 }) i) := by
      rw [List.foldl_append]
      rfl

/-- Every computed diagonal entry of the lower factor is one. -/
theorem ldl_unitDiagonal {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (i : Fin k × Fin 2) :
    (ldl K).lower i i = 1 := by
  -- Apply the fold invariant to the complete no-duplicate coordinate enumeration.
  exact ldlFold_lower_self_of_mem K (coordinateList k) { lower := 0, pivot := 0 } i
    (mem_coordinateList i) (coordinateList_nodup k)

/-- The computed factors satisfy the displayed unpivoted recurrence. -/
theorem ldl_pivot {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (i : Fin k × Fin 2) :
    (ldl K).pivot i = K i i - ∑ h : Fin k × Fin 2,
      if coordinateRank h < coordinateRank i then
        (ldl K).lower i h ^ 2 * (ldl K).pivot h else 0 := by
  -- Read the selected pivot update, then replace every prefix value by its completed value.
  let state := ((coordinateList k).take (coordinateRank i)).foldl (ldlStep K)
    { lower := 0, pivot := 0 }
  have invariant := ldlPrefixInvariant K i
  dsimp only at invariant
  have stable := ldlFold_pivot_of_not_mem K
    ((coordinateList k).drop (coordinateRank i + 1)) (ldlStep K state i) i
    (coordinateList_not_mem_drop_succ i)
  have selected : (ldl K).pivot i = (ldlStep K state i).pivot i := by
    rw [ldl_eq_fold_after_coordinate K i]
    exact stable
  rw [selected, ldlStep_pivot]
  apply congrArg (fun x : ℚ ↦ K i i - x)
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hrank : coordinateRank h < coordinateRank i
  · simp only [hrank, ite_true]
    rw [(invariant.2 h hrank).1, (invariant.2 h hrank).2 i]
  · simp only [hrank, ite_false]

/-- A strict lower entry created by one LDL step is its Schur-complement quotient. -/
private lemma ldlStep_lower_of_rank_lt {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (s : LDL k)
    (i j : Fin k × Fin 2) (hij : coordinateRank i < coordinateRank j) :
    (ldlStep K s i).lower j i =
      (K j i - ∑ r : Fin k × Fin 2,
        if coordinateRank r < coordinateRank i then
          s.lower j r * s.lower i r * s.pivot r else 0) /
        (ldlStep K s i).pivot i := by
  -- Both sides use the same pivot value introduced by this selected update.
  have hji : j ≠ i := by
    intro h
    subst j
    exact (Nat.lt_irrefl _ hij).elim
  rw [ldlStep_pivot]
  simp [ldlStep, hij, hji]

/-- A strictly lower entry of the computed factor satisfies the displayed quotient recurrence. -/
theorem ldl_lower {k : ℕ} (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (i j : Fin k × Fin 2) (hij : coordinateRank i < coordinateRank j) :
    (ldl K).lower j i =
      (K j i - ∑ r : Fin k × Fin 2,
        if coordinateRank r < coordinateRank i then
          (ldl K).lower j r * (ldl K).lower i r * (ldl K).pivot r else 0) /
        (ldl K).pivot i := by
  -- Read the selected column update and transport its prefix entries to the completed factors.
  let state := ((coordinateList k).take (coordinateRank i)).foldl (ldlStep K)
    { lower := 0, pivot := 0 }
  have invariant := ldlPrefixInvariant K i
  dsimp only at invariant
  have lowerStable := ldlFold_lower_of_not_mem K
    ((coordinateList k).drop (coordinateRank i + 1)) (ldlStep K state i) j i
    (coordinateList_not_mem_drop_succ i)
  have pivotStable := ldlFold_pivot_of_not_mem K
    ((coordinateList k).drop (coordinateRank i + 1)) (ldlStep K state i) i
    (coordinateList_not_mem_drop_succ i)
  have selectedLower : (ldl K).lower j i = (ldlStep K state i).lower j i := by
    rw [ldl_eq_fold_after_coordinate K i]
    exact lowerStable
  have selectedPivot : (ldl K).pivot i = (ldlStep K state i).pivot i := by
    rw [ldl_eq_fold_after_coordinate K i]
    exact pivotStable
  rw [selectedLower, ldlStep_lower_of_rank_lt K state i j hij, ← selectedPivot]
  apply congrArg (fun x : ℚ ↦ (K j i - x) / (ldl K).pivot i)
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hrank : coordinateRank r < coordinateRank i
  · simp only [hrank, ite_true]
    rw [(invariant.2 r hrank).1, (invariant.2 r hrank).2 i,
      (invariant.2 r hrank).2 j]
  · simp only [hrank, ite_false]

/-- A candidate LDL table satisfying the local rational recurrences has exactly
the pivots and strict lower entries produced by the existing fold evaluator.
No nonzero-pivot assumption is needed: both recurrences use total division. -/
theorem ldl_eq_of_recurrences {k : ℕ}
    (K L : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (D : (Fin k × Fin 2) → ℚ)
    (hD : ∀ i, D i = K i i - ∑ r : Fin k × Fin 2,
      if coordinateRank r < coordinateRank i then L i r ^ 2 * D r else 0)
    (hL : ∀ i j, coordinateRank i < coordinateRank j →
      L j i = (K j i - ∑ r : Fin k × Fin 2,
        if coordinateRank r < coordinateRank i then L j r * L i r * D r else 0) / D i) :
    (∀ i, (ldl K).pivot i = D i) ∧
      ∀ i j, coordinateRank i < coordinateRank j → (ldl K).lower j i = L j i := by
  have exactAt : ∀ n : ℕ, ∀ i : Fin k × Fin 2, coordinateRank i = n →
      (ldl K).pivot i = D i ∧
        ∀ j, coordinateRank i < coordinateRank j → (ldl K).lower j i = L j i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      have previous (r : Fin k × Fin 2) (hr : coordinateRank r < coordinateRank i) :=
        ih (coordinateRank r) (by simpa only [hi] using hr) r rfl
      have pivot : (ldl K).pivot i = D i := by
        rw [ldl_pivot, hD i]
        apply congrArg (fun x : ℚ ↦ K i i - x)
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : coordinateRank r < coordinateRank i
        · simp only [hr, ite_true]
          rw [(previous r hr).1, (previous r hr).2 i hr]
        · simp only [hr, ite_false]
      refine ⟨pivot, ?_⟩
      intro j hij
      rw [ldl_lower K i j hij, pivot, hL i j hij]
      apply congrArg (fun x : ℚ ↦ (K j i - x) / D i)
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : coordinateRank r < coordinateRank i
      · simp only [hr, ite_true]
        rw [(previous r hr).1, (previous r hr).2 i hr,
          (previous r hr).2 j (hr.trans hij)]
      · simp only [hr, ite_false]
  exact ⟨fun i ↦ (exactAt _ i rfl).1, fun i ↦ (exactAt _ i rfl).2⟩

/-- Entries of the computed lower factor above its row-major diagonal are zero. -/
private lemma ldl_lower_zero_of_rank_lt {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (i j : Fin k × Fin 2) (hij : coordinateRank i < coordinateRank j) :
    (ldl K).lower i j = 0 := by
  -- Column `j` is zero before selection, remains zero in its update, and is untouched later.
  let state := ((coordinateList k).take (coordinateRank j)).foldl (ldlStep K)
    { lower := 0, pivot := 0 }
  have invariant := ldlPrefixInvariant K j
  dsimp only at invariant
  have stateZero : state.lower i j = 0 := by
    exact ldlFold_lower_of_not_mem K ((coordinateList k).take (coordinateRank j))
      { lower := 0, pivot := 0 } i j invariant.1
  have hijNe : i ≠ j := by
    intro h
    subst j
    exact (Nat.lt_irrefl _ hij).elim
  have selectedZero : (ldlStep K state j).lower i j = 0 := by
    simp [ldlStep, hijNe, Nat.not_lt.mpr (Nat.le_of_lt hij), stateZero]
  have stable := ldlFold_lower_of_not_mem K
    ((coordinateList k).drop (coordinateRank j + 1)) (ldlStep K state j) i j
    (coordinateList_not_mem_drop_succ j)
  calc
    (ldl K).lower i j =
        (((coordinateList k).drop (coordinateRank j + 1)).foldl (ldlStep K)
          (ldlStep K state j)).lower i j := by rw [ldl_eq_fold_after_coordinate K j]
    _ = (ldlStep K state j).lower i j := stable
    _ = 0 := selectedZero

/-- An LDL contraction against row `i` consists of its strict rank prefix and diagonal term. -/
private lemma ldl_sum_eq_rankPrefix_add_diagonal {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (i j : Fin k × Fin 2) :
    (∑ h, (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h) =
      (∑ h, if coordinateRank h < coordinateRank i then
        (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h else 0) +
        (ldl K).lower j i * (ldl K).pivot i := by
  -- Every higher-rank term vanishes, while equal rank identifies the unique diagonal coordinate.
  calc
    (∑ h, (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h) =
        ∑ h, ((if coordinateRank h < coordinateRank i then
            (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h else 0) +
          if h = i then
            (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h else 0) := by
      apply Finset.sum_congr rfl
      intro h hh
      by_cases hrank : coordinateRank h < coordinateRank i
      · have hne : h ≠ i := by
          intro heq
          subst h
          exact (Nat.lt_irrefl _ hrank).elim
        simp [hrank, hne]
      · by_cases heq : h = i
        · subst h
          simp
        · have rankNe : coordinateRank i ≠ coordinateRank h := by
            intro rankEq
            exact heq (coordinateRank_injective rankEq.symm)
          have rankLt : coordinateRank i < coordinateRank h :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_gt hrank) rankNe
          rw [ldl_lower_zero_of_rank_lt K i h rankLt]
          simp [hrank, heq]
    _ = (∑ h, if coordinateRank h < coordinateRank i then
          (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h else 0) +
        (ldl K).lower j i * (ldl K).pivot i := by
      rw [Finset.sum_add_distrib]
      simp [ldl_unitDiagonal]

/-- The strict-lower recurrence reconstructs a matrix entry below the row-major diagonal. -/
private lemma ldl_factorization_entry_of_lower_rank {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (nonzero : ∀ i, (ldl K).pivot i ≠ 0) (i j : Fin k × Fin 2)
    (hij : coordinateRank i < coordinateRank j) :
    K j i = ∑ h, (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h := by
  -- Multiply the quotient recurrence by its nonzero pivot, then use triangular support.
  have recurrence := ldl_lower K i j hij
  have multiplied := (eq_div_iff (nonzero i)).mp recurrence
  have prefixOrder :
      (∑ h, if coordinateRank h < coordinateRank i then
        (ldl K).lower j h * (ldl K).lower i h * (ldl K).pivot h else 0) =
      ∑ h, if coordinateRank h < coordinateRank i then
        (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h else 0 := by
    apply Finset.sum_congr rfl
    intro h hh
    by_cases hrank : coordinateRank h < coordinateRank i
    · simp only [hrank, ite_true]
      ring
    · simp only [hrank, ite_false]
  rw [ldl_sum_eq_rankPrefix_add_diagonal K i j]
  rw [← prefixOrder]
  linarith

/-- The pivot recurrence reconstructs a diagonal matrix entry. -/
private lemma ldl_factorization_entry_self {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (i : Fin k × Fin 2) :
    K i i = ∑ h, (ldl K).lower i h * (ldl K).pivot h * (ldl K).lower i h := by
  -- Normalize the contraction to its prefix and diagonal, then apply the pivot recurrence.
  have recurrence := ldl_pivot K i
  have prefixOrder :
      (∑ h, if coordinateRank h < coordinateRank i then
        (ldl K).lower i h ^ 2 * (ldl K).pivot h else 0) =
      ∑ h, if coordinateRank h < coordinateRank i then
        (ldl K).lower i h * (ldl K).pivot h * (ldl K).lower i h else 0 := by
    apply Finset.sum_congr rfl
    intro h hh
    by_cases hrank : coordinateRank h < coordinateRank i
    · simp only [hrank, ite_true]
      ring
    · simp only [hrank, ite_false]
  rw [ldl_sum_eq_rankPrefix_add_diagonal K i i]
  rw [ldl_unitDiagonal, one_mul, ← prefixOrder]
  linarith

/-- A symmetric matrix with nonzero pivots is reconstructed by its exact `LDLᵀ` factors. -/
theorem ldl_factorization {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (symm : K.IsSymm)
    (nonzero : ∀ i, (ldl K).pivot i ≠ 0) :
    ∀ i j, K i j = ∑ h, (ldl K).lower i h * (ldl K).pivot h * (ldl K).lower j h := by
  -- Split by row-major rank; strict cases use the lower recurrence and equality uses the pivot.
  intro i j
  have symmEntry : K i j = K j i := by
    have entry := congrFun (congrFun symm j) i
    simpa only [Matrix.transpose_apply] using entry
  rcases lt_trichotomy (coordinateRank i) (coordinateRank j) with hij | heq | hji
  · calc
      K i j = K j i := symmEntry
      _ = ∑ h, (ldl K).lower j h * (ldl K).pivot h * (ldl K).lower i h :=
        ldl_factorization_entry_of_lower_rank K nonzero i j hij
      _ = ∑ h, (ldl K).lower i h * (ldl K).pivot h * (ldl K).lower j h := by
        apply Finset.sum_congr rfl
        intro h hh
        ring
  · have hijEq : i = j := coordinateRank_injective heq
    subst j
    exact ldl_factorization_entry_self K i
  · exact ldl_factorization_entry_of_lower_rank K nonzero j i hji

/-- All exact unpivoted pivots exceed a specified rational threshold. -/
def PositivePivots {k : ℕ} (threshold : ℚ)
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) : Prop :=
  ∀ i, threshold < (ldl K).pivot i

/-- If candidate LDL entries satisfy the rational recurrences and each candidate pivot
exceeds a strict rational threshold, every pivot of the fold evaluator exceeds that threshold. -/
theorem positivePivots_of_recurrences {k : ℕ}
    (K L : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (D : (Fin k × Fin 2) → ℚ) (threshold : ℚ)
    (hD : ∀ i, D i = K i i - ∑ r : Fin k × Fin 2,
      if coordinateRank r < coordinateRank i then L i r ^ 2 * D r else 0)
    (hL : ∀ i j, coordinateRank i < coordinateRank j →
      L j i = (K j i - ∑ r : Fin k × Fin 2,
        if coordinateRank r < coordinateRank i then L j r * L i r * D r else 0) / D i)
    (hpos : ∀ i, threshold < D i) : PositivePivots threshold K := by
  intro i
  rw [(ldl_eq_of_recurrences K L D hD hL).1 i]
  exact hpos i

/-- Pointwise characterization of the positive-pivot check. -/
theorem positivePivots_iff {k : ℕ} (threshold : ℚ)
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) :
    PositivePivots threshold K ↔ ∀ i, threshold < (ldl K).pivot i := by
  -- The predicate is defined pointwise on the computed pivots.
  rfl

/-- Positive pivots above a nonnegative threshold are nonzero. -/
theorem positivePivots_ne_zero {k : ℕ} {threshold : ℚ}
    {K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ}
    (threshold_nonneg : 0 ≤ threshold) (pivots : PositivePivots threshold K) :
    ∀ i, (ldl K).pivot i ≠ 0 := by
  -- Every pivot is strictly above a nonnegative threshold.
  intro i
  exact ne_of_gt (lt_of_le_of_lt threshold_nonneg (pivots i))

/-- On a finite index type, a finitely supported rational quadratic contraction is a double sum. -/
private lemma rationalFinsuppMatrixQuadratic_eq {ι : Type u} [Fintype ι]
    (M : Matrix ι ι ℚ) (x : ι →₀ ℚ) :
    x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
      ∑ i, ∑ j, M i j * x i * x j := by
  -- Finite support sums may be expanded over `univ`, and rational star is trivial.
  classical
  simp only [star_trivial]
  rw [Finsupp.sum_fintype]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finsupp.sum_fintype]
    · apply Finset.sum_congr rfl
      intro j hj
      ring
    · intro j
      simp
  · intro i
    simp

/-- The quadratic contraction of a symmetric matrix is the pivot-weighted sum of LDL squares. -/
private lemma ldl_quadratic_eq_sum_squares {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) (symm : K.IsSymm)
    (nonzero : ∀ i, (ldl K).pivot i ≠ 0) (x : Fin k × Fin 2 → ℚ) :
    (∑ i, ∑ j, K i j * x i * x j) =
      ∑ h, (ldl K).pivot h * (∑ i, (ldl K).lower i h * x i) ^ 2 := by
  -- Expand the factorization and commute the three finite sums to group each pivot column.
  calc
    (∑ i, ∑ j, K i j * x i * x j) =
        ∑ i, ∑ j, ∑ h,
          ((ldl K).lower i h * (ldl K).pivot h * (ldl K).lower j h) *
            x i * x j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [ldl_factorization K symm nonzero i j, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i, ∑ h, ∑ j,
          ((ldl K).lower i h * (ldl K).pivot h * (ldl K).lower j h) *
            x i * x j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ h, ∑ i, ∑ j,
          ((ldl K).lower i h * (ldl K).pivot h * (ldl K).lower j h) *
            x i * x j := by
      rw [Finset.sum_comm]
    _ = ∑ h, (ldl K).pivot h * (∑ i, (ldl K).lower i h * x i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro h hh
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- A symmetric exact matrix with positive unpivoted pivots is positive semidefinite. -/
theorem posSemidef_of_positivePivots {k : ℕ} {threshold : ℚ}
    {K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ} (symm : K.IsSymm)
    (threshold_nonneg : 0 ≤ threshold) (pivots : PositivePivots threshold K) :
    K.PosSemidef := by
  -- Rewrite every quadratic contraction as a sum of nonnegative pivot-weighted squares.
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr symm, ?_⟩
  intro x
  rw [rationalFinsuppMatrixQuadratic_eq,
    ldl_quadratic_eq_sum_squares K symm (positivePivots_ne_zero threshold_nonneg pivots) x]
  apply Finset.sum_nonneg
  intro h hh
  exact mul_nonneg (le_of_lt (lt_of_le_of_lt threshold_nonneg (pivots h))) (sq_nonneg _)

end ADMM.FiniteMemory.Reconstruction
