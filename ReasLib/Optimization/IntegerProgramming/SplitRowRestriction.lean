/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitBasis
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.LinearProgramming.RowRestriction

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import ReasLib.Optimization.IntegerProgramming.SplitCuts

/-!
# Split closures of row-restricted polyhedra

When a row set admits a unique multiplier representing a split normal and the
split strictly shrinks its row-restricted polyhedron, the split hull is obtained
by adding one cut from that multiplier. For a nonempty feasible region, the
pure-integer split closure equals the intersection of the split closures of the
systems restricted to all linearly independent row sets.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.1.
-/

public section

open scoped Matrix SplitHullNotation

namespace Matrix

variable {m n : ℕ}

/-- Every split hull of a polyhedron is contained in the ambient polyhedron. -/
private theorem split_hull_subset_of_is_polyhedron
    (P : Set (Fin n → ℝ))
    (hP : is_polyhedron P)
    (π : Fin n → ℤ)
    (π0 : ℤ) :
    P^(π, π0) ⊆ P :=
  split_hull_subset_of_convex P hP.convex π π0

/-- A singleton row set is linearly independent if its unique row is nonzero. -/
private theorem singleton_mem_independentRowSets_of_row_ne_zero
    (A : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin m}
    (hi : A i ≠ 0) :
    ({i} : Finset (Fin m)) ∈ independentRowSets A := by
  -- A singleton family is linearly independent as soon as its only vector is nonzero.
  rw [mem_independentRowSets_iff]
  refine (linearIndependent_subsingleton_index_iff (R := ℝ)
    (f := fun j : {j // j ∈ ({i} : Finset (Fin m))} ↦ A j.1)).2 ?_
  intro j
  have hj : j.1 = i := Finset.mem_singleton.mp j.2
  simpa [hj] using hi

/-- For a nonempty feasible region and a fixed split, membership in every split hull
indexed by a linearly independent row set implies ambient feasibility. Singleton sets
recover the nonzero row inequalities, and feasibility handles the zero rows. -/
private theorem mem_primal_feasible_region_of_mem_independentRowSplitHulls
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP : (primal_feasible_region A b).Nonempty)
    (π : Fin n → ℤ)
    (π0 : ℤ)
    {x : Fin n → ℝ}
    (hx :
      ∀ B : Finset (Fin m), B ∈ independentRowSets A →
        x ∈ (rowRestrictedPolyhedron A b B)^(π, π0)) :
    x ∈ primal_feasible_region A b := by
  -- Check the ambient row inequalities one row at a time.
  intro i
  by_cases hi : A i = 0
  · rcases hP with ⟨y, hy⟩
    have hyi : 0 ≤ b i := by
      simpa [Matrix.mulVec, dotProduct, hi] using hy i
    simpa [Matrix.mulVec, dotProduct, hi] using hyi
  · have hB : ({i} : Finset (Fin m)) ∈ independentRowSets A :=
      singleton_mem_independentRowSets_of_row_ne_zero A hi
    have hxB := hx {i} hB
    have hxPB :
        x ∈ rowRestrictedPolyhedron A b ({i} : Finset (Fin m)) := by
      -- Strip the split hull down to the underlying singleton-row polyhedron.
      exact split_hull_subset_of_is_polyhedron (rowRestrictedPolyhedron A b ({i} : Finset (Fin m)))
        (is_polyhedron_rowRestrictedPolyhedron A b ({i} : Finset (Fin m))) π π0 hxB
    have hrow :=
      (mem_rowRestrictedPolyhedron_rows_iff A b ({i} : Finset (Fin m)) x).mp hxPB i (by simp)
    simpa using hrow

/-- The support of a basic multiplier for a nonzero split normal is a linearly independent
row set. The multiplier reproduces the normal and vanishes off that support. -/
private theorem supportBasisData_of_basicRowMultiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (π : {π : Fin n → ℤ // π ≠ 0})
    (u : Fin m → ℝ)
    (huBasic : u ∈ basic_row_multiplier_set A π.1) :
    row_multiplier_support u ∈ independentRowSets A ∧
      IsSupportedSplitRowMultiplier A π.1 (row_multiplier_support u) u := by
  rcases (mem_basic_row_multiplier_set_iff A π.1 u).mp huBasic with ⟨huRow, huIndep⟩
  refine ⟨?_, ?_⟩
  · -- The basic multiplier hypothesis already records linear independence on the support rows.
    exact (mem_independentRowSets_iff A (row_multiplier_support u)).2 huIndep
  · -- Unfold the support package into the row equation and vanishing-off-support statement.
    refine (isSupportedSplitRowMultiplier_iff A π.1 (row_multiplier_support u) u).2 ?_
    refine ⟨huRow, ?_⟩
    intro i hi
    by_contra hu_ne_zero
    exact hi ((mem_row_multiplier_support_iff u i).2 hu_ne_zero)

/-- Reindexing the support of `u` preserves the dot product of `w` with `g` whenever
`w` vanishes outside that support. -/
private theorem reindexedSupportDot_eq
    (u w g : Fin m → ℝ)
    (hw_zero : ∀ i : Fin m, i ∉ row_multiplier_support u → w i = 0) :
    let B : Finset (Fin m) := row_multiplier_support u
    let e : {i // i ∈ B} ≃ Fin B.card := Finset.equivFin B
    (fun k : Fin B.card ↦ w (e.symm k).1) ⬝ᵥ
        (fun k : Fin B.card ↦ g (e.symm k).1) =
      w ⬝ᵥ g := by
  -- First undo the `Finset.equivFin` reindexing, then restore the dropped zero coordinates.
  dsimp
  change
    Finset.sum Finset.univ
      (fun k : Fin (row_multiplier_support u).card ↦
        w ((Finset.equivFin (row_multiplier_support u)).symm k).1 *
          g ((Finset.equivFin (row_multiplier_support u)).symm k).1) =
      Finset.sum Finset.univ (fun i : Fin m ↦ w i * g i)
  calc
    _ = Finset.sum (row_multiplier_support u).attach (fun i ↦ w i.1 * g i.1) := by
          simpa using (Finset.equivFin (row_multiplier_support u)).symm.sum_comp
            (fun i : {i // i ∈ row_multiplier_support u} ↦ w i.1 * g i.1)
    _ = Finset.sum (row_multiplier_support u) (fun i : Fin m ↦ w i * g i) := by
          simpa using
            Finset.sum_attach (row_multiplier_support u) (fun i : Fin m ↦ w i * g i)
    _ = Finset.sum Finset.univ (fun i : Fin m ↦ if u i ≠ 0 then w i * g i else 0) := by
          rw [row_multiplier_support, Finset.sum_filter]
    _ = Finset.sum Finset.univ (fun i : Fin m ↦ w i * g i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          by_cases hiu : u i ≠ 0
          · simp [hiu]
          · have hi_support : i ∉ row_multiplier_support u := by
              simp [row_multiplier_support, hiu]
            simp [hiu, hw_zero i hi_support]
    _ = Finset.sum Finset.univ (fun i : Fin m ↦ w i * g i) := by
          rfl

/-- For a nonempty feasible region `{x | A *ᵥ x ≤ b}`, its pure-integer split closure
equals the intersection of the split closures obtained by restricting the inequalities
to every linearly independent row set. -/
theorem split_closure_eq_iInter_rowRestrictedPolyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP : (primal_feasible_region A b).Nonempty) :
    (primal_feasible_region A b)^split =
      ⋂ B ∈ independentRowSets A, (rowRestrictedPolyhedron A b B)^split := by
  ext x
  constructor
  · intro hx
    have hxSplit :
        ∀ B : Finset (Fin m), B ∈ independentRowSets A →
          x ∈ (rowRestrictedPolyhedron A b B)^split := by
      intro B hB
      rw [mem_split_closure_iff]
      intro π π0
      exact split_hull_mono (primal_feasible_region_subset_rowRestrictedPolyhedron A b B)
        ((mem_split_closure_iff (primal_feasible_region A b) x).mp hx π π0)
    simpa [Set.mem_iInter] using hxSplit
  · intro hx
    rw [mem_split_closure_iff]
    intro π π0
    have hxInter :
        ∀ B : Finset (Fin m), B ∈ independentRowSets A →
          x ∈ (rowRestrictedPolyhedron A b B)^split := by
      simpa [Set.mem_iInter] using hx
    have hxAll :
        ∀ B : Finset (Fin m), B ∈ independentRowSets A →
          x ∈ (rowRestrictedPolyhedron A b B)^(π.1, π0) := by
      intro B hB
      have hxB : x ∈ (rowRestrictedPolyhedron A b B)^split := hxInter B hB
      exact (mem_split_closure_iff (rowRestrictedPolyhedron A b B) x).mp hxB π π0
    have hxPoly : x ∈ primal_feasible_region A b :=
      mem_primal_feasible_region_of_mem_independentRowSplitHulls A b hP π.1 π0 hxAll
    -- Transport each basic cut to the system restricted to the support of its multiplier.
    let s := Split.ofPureNormal π π0
    have hxSplit : x ∈ split_polyhedron A b s := by
      rw [split_polyhedron_eq_basic_split_cut_system A b s]
      refine (mem_basic_split_cut_system_iff A b s.π s.π0 x).2 ?_
      refine ⟨hxPoly, ?_⟩
      intro u huBasic hub_left hub_right
      let B : Finset (Fin m) := row_multiplier_support u
      have hBasisData := supportBasisData_of_basicRowMultiplier A π u huBasic
      have hB : B ∈ independentRowSets A := by
        simpa [B] using hBasisData.1
      let e : {i // i ∈ B} ≃ Fin B.card := Finset.equivFin B
      let A_B : Matrix (Fin B.card) (Fin n) ℝ :=
        (rowSubmatrix A B).reindex e (Equiv.refl _)
      let b_B : Fin B.card → ℝ := rowSubvector b B ∘ e.symm
      let u_B : Fin B.card → ℝ := fun k ↦ u (e.symm k).1
      have hPB_eq : rowRestrictedPolyhedron A b B = primal_feasible_region A_B b_B :=
        rowRestrictedPolyhedron_eq_primal_feasible_region A b B
      have hxRestricted :
          x ∈ split_polyhedron A_B b_B s := by
        refine (mem_split_polyhedron_iff).2 ?_
        simpa only [s, Split.ofPureNormal, Split.ofSupportedNormal, hPB_eq] using hxAll B hB
      have huB_basic :
          u_B ∈ basic_row_multiplier_set A_B s.π := by
        -- The support-restricted multiplier keeps the same split row and now has full support.
        refine (mem_basic_row_multiplier_set_iff A_B s.π u_B).2 ?_
        constructor
        · -- The left multiplication is just the ambient row equation summed over the true support.
          ext j
          have huRow : u ᵥ* A = fun j : Fin n ↦ (π.1 j : ℝ) := hBasisData.2.1
          have huB_row :
              (u_B ᵥ* A_B) j = (u ᵥ* A) j := by
            exact reindexedSupportDot_eq u u (fun i : Fin m ↦ A i j) hBasisData.2.2
          exact huB_row.trans (congrFun huRow j)
        · have hRows :
              LinearIndependent ℝ (fun i : {i // i ∈ B} ↦ rowSubmatrix A B i) := by
            exact (mem_independentRowSets_iff A B).mp hB
          have hRows_reindexed :
              LinearIndependent ℝ (fun k : Fin B.card ↦ A_B k) := by
            exact hRows.comp e.symm e.symm.injective
          have huB_nonzero : ∀ k : Fin B.card, u_B k ≠ 0 := by
            intro k
            simpa [u_B] using (mem_row_multiplier_support_iff u ((e.symm k).1)).1 ((e.symm k).2)
          have huB_support :
              row_multiplier_support u_B = Finset.univ := by
            ext k
            simp [row_multiplier_support, u_B, huB_nonzero k]
          rw [RowMultiplierHasIndependentSupportRows, huB_support]
          exact hRows_reindexed.comp (fun i : {k // k ∈ (Finset.univ : Finset (Fin B.card))} ↦ i.1)
            (fun _ _ h => Subtype.ext h)
      have huB_dot :
          u_B ⬝ᵥ b_B = u ⬝ᵥ b := by
        -- The restricted right-hand side is just the ambient one summed over the support of `u`.
        change
          (fun k : Fin B.card ↦ u (e.symm k).1) ⬝ᵥ (fun k : Fin B.card ↦ b (e.symm k).1) =
            u ⬝ᵥ b
        simpa [B, e] using
          reindexedSupportDot_eq u u b (fun i hi ↦ hBasisData.2.2 i (by simpa [B] using hi))
      have hcutRestricted :
          split_cut_value A_B b_B u_B s.π0 x =
            split_cut_value A b u s.π0 x := by
        -- Both normalized slack terms are unchanged by restricting to the actual support of `u`.
        have hslack :
            b_B - A_B *ᵥ x = fun k : Fin B.card ↦ (b - A *ᵥ x) ((e.symm k).1) := by
          funext k
          simp [b_B, A_B, e, rowSubvector, rowSubmatrix, Matrix.reindex_apply,
            Matrix.mulVec, dotProduct]
        have hpos_zero :
            ∀ i : Fin m, i ∉ row_multiplier_support u → row_multiplier_pos u i = 0 := by
          intro i hi
          have hui : u i = 0 := hBasisData.2.2 i hi
          simp [row_multiplier_pos, hui]
        have hneg_zero :
            ∀ i : Fin m, i ∉ row_multiplier_support u → row_multiplier_neg u i = 0 := by
          intro i hi
          have hui : u i = 0 := hBasisData.2.2 i hi
          simp [row_multiplier_neg, hui]
        have hpos_dot :
            row_multiplier_pos u_B ⬝ᵥ (b_B - A_B *ᵥ x) =
              row_multiplier_pos u ⬝ᵥ (b - A *ᵥ x) := by
          rw [hslack]
          exact reindexedSupportDot_eq u (row_multiplier_pos u) (b - A *ᵥ x) hpos_zero
        have hneg_dot :
            row_multiplier_neg u_B ⬝ᵥ (b_B - A_B *ᵥ x) =
              row_multiplier_neg u ⬝ᵥ (b - A *ᵥ x) := by
          rw [hslack]
          exact reindexedSupportDot_eq u (row_multiplier_neg u) (b - A *ᵥ x) hneg_zero
        simp [split_cut_value, hpos_dot, hneg_dot, huB_dot]
      have hcutB :
          1 ≤ split_cut_value A_B b_B u_B s.π0 x := by
        have hub_left_B : (s.π0 : ℝ) < u_B ⬝ᵥ b_B := by
          simpa [s, Split.ofPureNormal, huB_dot] using hub_left
        have hub_right_B : u_B ⬝ᵥ b_B < (s.π0 : ℝ) + 1 := by
          simpa [s, Split.ofPureNormal, huB_dot] using hub_right
        exact validSplitCutValue_of_memSplitPolyhedron
          A_B b_B s hxRestricted u_B huB_basic hub_left_B hub_right_B
      have hcutAmbient : 1 ≤ split_cut_value A b u π0 x := by
        calc
          1 ≤ split_cut_value A_B b_B u_B s.π0 x := hcutB
          _ = split_cut_value A b u π0 x := by
              simpa only [s, Split.ofPureNormal, Split.ofSupportedNormal] using hcutRestricted
      exact hcutAmbient
    have hxSplit' : x ∈ (primal_feasible_region A b)^(s.π, s.π0) :=
      (mem_split_polyhedron_iff).1 hxSplit
    simpa only [s, Split.ofPureNormal, Split.ofSupportedNormal] using hxSplit'

end Matrix
