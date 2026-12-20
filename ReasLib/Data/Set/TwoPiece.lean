/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

/-!
# Splitting a set into two pieces

A set `E` splits `T` into the disjoint sets `T ∩ E` and `T \ E`. The
natural-number-indexed family places these pieces at indices zero and one and
is empty thereafter. Its indexed union is `T`. The `Fin 2` version contains
just the two pieces and is also pairwise disjoint.

## References

* Terence Tao, *Analysis II*, Section 7.3.
-/

public section

/-- A countable family built from a two-piece split of a set. -/
@[expose] def Set.twoPieceFamily
    {α : Type*} (E T : Set α) :
    ℕ → Set α := fun n => if n = 0 then T ∩ E else if n = 1 then T \ E else ∅

/-- The two-piece family is pairwise disjoint and unions back to `T`. -/
lemma Set.twoPieceFamily_properties
    {α : Type*} (E T : Set α) :
    Pairwise
        (fun i j : ℕ =>
          Disjoint (Set.twoPieceFamily E T i)
            (Set.twoPieceFamily E T j)) ∧
      (⋃ n : ℕ, Set.twoPieceFamily E T n) = T := by
  have hDisjInterDiff : Disjoint (T ∩ E) (T \ E) := by
    refine Set.disjoint_left.2 ?_
    intro x hxInter hxDiff
    exact hxDiff.2 hxInter.2
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i with
    | zero =>
        cases j with
        | zero => exact (hij rfl).elim
        | succ j =>
            cases j with
            | zero =>
                simpa [Set.twoPieceFamily] using hDisjInterDiff
            | succ j =>
                simp [Set.twoPieceFamily]
    | succ i =>
        cases i with
        | zero =>
            cases j with
            | zero =>
                simpa [disjoint_comm, Set.twoPieceFamily] using hDisjInterDiff
            | succ j =>
                cases j with
                | zero => exact (hij rfl).elim
                | succ j => simp [Set.twoPieceFamily]
        | succ i =>
            cases j with
            | zero => simp [Set.twoPieceFamily]
            | succ j =>
                cases j with
                | zero => simp [Set.twoPieceFamily]
                | succ j => simp [Set.twoPieceFamily]
  · ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      cases n with
      | zero =>
          have hxInter : x ∈ T ∩ E := by
            simpa [Set.twoPieceFamily] using hn
          exact hxInter.1
      | succ n =>
          cases n with
          | zero =>
              have hxDiff : x ∈ T \ E := by
                simpa [Set.twoPieceFamily] using hn
              exact hxDiff.1
          | succ n =>
              simp [Set.twoPieceFamily] at hn
    · intro hx
      by_cases hxE : x ∈ E
      · have hx0 : x ∈ Set.twoPieceFamily E T 0 := by
          simp [Set.twoPieceFamily, hx, hxE]
        exact Set.mem_iUnion.mpr ⟨0, hx0⟩
      · have hx1 : x ∈ Set.twoPieceFamily E T 1 := by
          simp [Set.twoPieceFamily, hx, hxE]
        exact Set.mem_iUnion.mpr ⟨1, hx1⟩

/-- The zeroth member of the two-piece family is the intersection. -/
@[simp] theorem Set.twoPieceFamily_zero {α : Type*} (E T : Set α) :
    Set.twoPieceFamily E T 0 = T ∩ E := rfl

/-- The first member of the two-piece family is the set difference. -/
@[simp] theorem Set.twoPieceFamily_one {α : Type*} (E T : Set α) :
    Set.twoPieceFamily E T 1 = T \ E := rfl

/-- Every member after the first two members of the two-piece family is empty. -/
@[simp] theorem Set.twoPieceFamily_succ_succ {α : Type*} (E T : Set α) (n : ℕ) :
    Set.twoPieceFamily E T (n + 1 + 1) = ∅ := by
  simp [Set.twoPieceFamily]

/-- The partition of `T` indexed by `Fin 2` has `T ∩ E` at index zero and
`T \ E` at index one. -/
@[expose] def Set.twoPieceFamilyFin {α : Type*} (E T : Set α) : Fin 2 → Set α :=
  fun i => if (i : ℕ) = 0 then T ∩ E else T \ E

/-- The two pieces of the finite partition of `T` by `E` are pairwise disjoint. -/
theorem Set.pairwiseDisjoint_twoPieceFamilyFin {α : Type*} (E T : Set α) :
    Pairwise (fun i j : Fin 2 =>
      Disjoint (Set.twoPieceFamilyFin E T i) (Set.twoPieceFamilyFin E T j)) := by
  have hFamily (i : Fin 2) : Set.twoPieceFamilyFin E T i = Set.twoPieceFamily E T i.val := by
    by_cases hZero : i.val = 0
    · simp [Set.twoPieceFamilyFin, Set.twoPieceFamily, hZero]
    · have hOne : i.val = 1 := by
        have hi := i.isLt
        omega
      simp [Set.twoPieceFamilyFin, Set.twoPieceFamily, hOne]
  intro i j hij
  rw [hFamily i, hFamily j]
  exact (Set.twoPieceFamily_properties E T).1 (fun h => hij (Fin.ext h))
