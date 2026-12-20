/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitBasis
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.IntegerProgramming.SplitCuts
public import ReasLib.Optimization.LinearProgramming.RowRestriction

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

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

/-- If the split normal `π` has a unique row multiplier supported on `B`,
the rows indexed by `B` are linearly independent. -/
theorem linearIndependent_rows_of_mem_splitBasisFamily
    (A : Matrix (Fin m) (Fin n) ℝ)
    (π : Fin n → ℤ)
    (B : Finset (Fin m))
    (hB : B ∈ splitBasisFamily A π) :
    LinearIndependent ℝ (fun i : {i // i ∈ B} ↦ A i.1) := by
  -- It suffices to show that the restricted left-multiplication map is injective.
  change LinearIndependent ℝ (rowSubmatrix A B).row
  apply (Matrix.vecMul_injective_iff).1
  intro v w hvw
  rcases (mem_splitBasisFamily_iff A π B).mp hB with ⟨u, hu, hu_unique⟩
  let d : Fin m → ℝ :=
    fun i ↦ if hi : i ∈ B then v ⟨i, hi⟩ - w ⟨i, hi⟩ else 0
  have hdA : d ᵥ* A = 0 := by
    calc
      d ᵥ* A = (v - w) ᵥ* rowSubmatrix A B := by
        simpa [d] using vecMul_zeroExtend_eq_rowSubmatrix A B (v - w)
      _ = v ᵥ* rowSubmatrix A B - w ᵥ* rowSubmatrix A B := by
        rw [Matrix.sub_vecMul]
      _ = 0 := sub_eq_zero.mpr hvw
  have hu_add_d : IsSupportedSplitRowMultiplier A π B (u + d) := by
    -- Adding the restricted kernel vector preserves both the row equation and the support.
    rw [isSupportedSplitRowMultiplier_iff]
    constructor
    · calc
        (u + d) ᵥ* A = u ᵥ* A + d ᵥ* A := by rw [Matrix.add_vecMul]
        _ = (fun j : Fin n ↦ (π j : ℝ)) + 0 := by rw [hu.1, hdA]
        _ = fun j : Fin n ↦ (π j : ℝ) := add_zero _
    · intro i hi
      simp [hu.2 i hi, d, hi]
  have hu_kernel : u + d = u := hu_unique (u + d) hu_add_d
  -- Equality of the extended coefficients recovers equality on every index of `B`.
  funext i
  have hi := congrFun hu_kernel i.1
  simp only [Pi.add_apply, d, dite_eq_left i.2] at hi
  exact sub_eq_zero.mp (add_left_cancel (hi.trans (add_zero _).symm))

/-- If the multiplier `u` vanishes outside `B`, restricting and canonically reindexing
the matrix, right-hand side, and multiplier to `B` preserves the split-cut value at `x`. -/
theorem split_cut_value_restrictRows_eq_of_zero_off
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m))
    (u : Fin m → ℝ)
    (π0 : ℤ)
    (x : Fin n → ℝ)
    (hu_zero : ∀ i : Fin m, i ∉ B → u i = 0) :
    split_cut_value
        ((rowSubmatrix A B).reindex (Finset.equivFin B) (Equiv.refl _))
        (rowSubvector b B ∘ (Finset.equivFin B).symm)
        (fun k : Fin B.card ↦ u ((Finset.equivFin B).symm k).1) π0 x =
      split_cut_value A b u π0 x := by
  -- First identify the reindexed slack vector and all three dot products in the formula.
  have hslack :
      (rowSubvector b B ∘ (Finset.equivFin B).symm) -
          (rowSubmatrix A B).reindex (Finset.equivFin B) (Equiv.refl _) *ᵥ x =
        fun k : Fin B.card ↦ (b - A *ᵥ x) ((Finset.equivFin B).symm k).1 := by
    funext k
    simp [rowSubvector, rowSubmatrix, Matrix.reindex_apply, Matrix.mulVec, dotProduct]
  have hpos_zero : ∀ i : Fin m, i ∉ B → row_multiplier_pos u i = 0 := by
    intro i hi
    simp [row_multiplier_pos, hu_zero i hi]
  have hneg_zero : ∀ i : Fin m, i ∉ B → row_multiplier_neg u i = 0 := by
    intro i hi
    simp [row_multiplier_neg, hu_zero i hi]
  have hu_dot :
      (fun k : Fin B.card ↦ u ((Finset.equivFin B).symm k).1) ⬝ᵥ
          (rowSubvector b B ∘ (Finset.equivFin B).symm) =
        u ⬝ᵥ b := by
    exact dotProduct_restrictRows_eq_of_zero_off B u b hu_zero
  have hpos_dot :
      row_multiplier_pos (fun k : Fin B.card ↦ u ((Finset.equivFin B).symm k).1) ⬝ᵥ
          ((rowSubvector b B ∘ (Finset.equivFin B).symm) -
            (rowSubmatrix A B).reindex (Finset.equivFin B) (Equiv.refl _) *ᵥ x) =
        row_multiplier_pos u ⬝ᵥ (b - A *ᵥ x) := by
    rw [hslack]
    exact dotProduct_restrictRows_eq_of_zero_off B (row_multiplier_pos u) (b - A *ᵥ x) hpos_zero
  have hneg_dot :
      row_multiplier_neg (fun k : Fin B.card ↦ u ((Finset.equivFin B).symm k).1) ⬝ᵥ
          ((rowSubvector b B ∘ (Finset.equivFin B).symm) -
            (rowSubmatrix A B).reindex (Finset.equivFin B) (Equiv.refl _) *ᵥ x) =
        row_multiplier_neg u ⬝ᵥ (b - A *ᵥ x) := by
    rw [hslack]
    exact dotProduct_restrictRows_eq_of_zero_off B (row_multiplier_neg u) (b - A *ᵥ x) hneg_zero
  -- Substitution into the two normalized slack terms now closes definitionally.
  unfold split_cut_value
  rw [hpos_dot, hneg_dot, hu_dot]

/-- If `B` admits a unique supported multiplier `ubar` for the split normal `π` and its
row-restricted polyhedron has a proper split hull, that hull is the intersection of the
row-restricted polyhedron with the split-cut halfspace defined by the ambient multiplier `ubar`. -/
theorem split_hull_rowRestrictedPolyhedron_eq_inter_cut
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m))
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (ubar : Fin m → ℝ)
    (hubar : IsSupportedSplitRowMultiplier A π B ubar)
    (hB : B ∈ splitBasisFamily A π)
    (hproper : (rowRestrictedPolyhedron A b B)^(π, π0) ≠ rowRestrictedPolyhedron A b B) :
    (rowRestrictedPolyhedron A b B)^(π, π0) =
      rowRestrictedPolyhedron A b B ∩
        (split_cut_value A b ubar π0) ⁻¹' Set.Ici (1 : ℝ) := by
  -- Properness first rules out the degenerate zero split on the convex row-restricted polyhedron.
  have hπ : π ≠ 0 := by
    intro hzero
    apply hproper
    calc
      (rowRestrictedPolyhedron A b B)^(π, π0) = convexHull ℝ (rowRestrictedPolyhedron A b B) := by
        rw [hzero]
        exact split_hull_zero_eq_convexHull (rowRestrictedPolyhedron A b B) π0
      _ = rowRestrictedPolyhedron A b B :=
        convexHull_eq_self.2 (is_polyhedron_rowRestrictedPolyhedron A b B).convex
  let e : {i // i ∈ B} ≃ Fin B.card := Finset.equivFin B
  let A_B : Matrix (Fin B.card) (Fin n) ℝ :=
    (rowSubmatrix A B).reindex e (Equiv.refl _)
  let b_B : Fin B.card → ℝ := rowSubvector b B ∘ e.symm
  let u_B : Fin B.card → ℝ := fun k ↦ ubar (e.symm k).1
  let s := Split.ofPureNormal ⟨π, hπ⟩ π0
  have hPB_eq : rowRestrictedPolyhedron A b B = primal_feasible_region A_B b_B :=
    rowRestrictedPolyhedron_eq_primal_feasible_region A b B
  have hRows : LinearIndependent ℝ (fun i : {i // i ∈ B} ↦ A i.1) :=
    linearIndependent_rows_of_mem_splitBasisFamily A π B hB
  have hRows_reindexed : LinearIndependent ℝ (fun k : Fin B.card ↦ A_B k) := by
    exact hRows.comp e.symm e.symm.injective
  have huB_row : u_B ᵥ* A_B = fun j : Fin n ↦ (π j : ℝ) := by
    -- The supported ambient multiplier retains its row equation after restriction and reindexing.
    ext j
    have hdot := dotProduct_restrictRows_eq_of_zero_off B ubar (fun i : Fin m ↦ A i j) hubar.2
    calc
      (u_B ᵥ* A_B) j = (ubar ᵥ* A) j := by
        simpa [u_B, A_B, e, rowSubmatrix, Matrix.vecMul, dotProduct,
          Matrix.reindex_apply] using hdot
      _ = (π j : ℝ) := congrFun hubar.1 j
  have huB_basic : u_B ∈ basic_row_multiplier_set A_B π := by
    refine (mem_basic_row_multiplier_set_iff A_B π u_B).2 ⟨huB_row, ?_⟩
    -- Independence of all reindexed rows passes to the subfamily on the support of `u_B`.
    rw [RowMultiplierHasIndependentSupportRows]
    exact hRows_reindexed.comp
      (fun i : {k // k ∈ row_multiplier_support u_B} ↦ i.1)
      (fun _ _ h ↦ Subtype.ext h)
  have huB_unique :
      ∀ v : Fin B.card → ℝ, v ∈ basic_row_multiplier_set A_B π → v = u_B := by
    intro v hv
    have hinjective : Function.Injective A_B.vecMul :=
      (Matrix.vecMul_injective_iff).2 hRows_reindexed
    apply hinjective
    exact ((mem_basic_row_multiplier_set_iff A_B π v).mp hv).1.trans huB_row.symm
  have hcut_eq :
      split_cut_value A_B b_B u_B π0 = split_cut_value A b ubar π0 := by
    -- Package the pointwise finite-sum calculation as equality of the two cut functions.
    funext x
    simpa [A_B, b_B, u_B, e] using
      split_cut_value_restrictRows_eq_of_zero_off A b B ubar π0 x hubar.2
  have hsplit_eq :
      (rowRestrictedPolyhedron A b B)^(π, π0) = basic_split_cut_system A_B b_B π π0 := by
    -- Use the basic split-cut system formula for the reindexed pure split.
    rw [hPB_eq]
    exact split_polyhedron_eq_basic_split_cut_system A_B b_B s
  have hsystem :=
    basic_split_cut_system_eq_ite_of_unique_multiplier
      A_B b_B π π0 u_B huB_basic huB_unique
  have hgap : (π0 : ℝ) < u_B ⬝ᵥ b_B ∧ u_B ⬝ᵥ b_B < (π0 : ℝ) + 1 := by
    -- An inactive multiplier would make the split hull the whole row-restricted polyhedron.
    by_contra hnot_gap
    rw [ite_eq_right hnot_gap] at hsystem
    apply hproper
    calc
      (rowRestrictedPolyhedron A b B)^(π, π0) = basic_split_cut_system A_B b_B π π0 := hsplit_eq
      _ = primal_feasible_region A_B b_B := hsystem
      _ = rowRestrictedPolyhedron A b B := hPB_eq.symm
  -- The active branch is the desired single halfspace; transport it back to the ambient rows.
  rw [ite_eq_left hgap] at hsystem
  calc
    (rowRestrictedPolyhedron A b B)^(π, π0) = basic_split_cut_system A_B b_B π π0 := hsplit_eq
    _ = primal_feasible_region A_B b_B ∩
        (split_cut_value A_B b_B u_B π0) ⁻¹' Set.Ici (1 : ℝ) := hsystem
    _ = rowRestrictedPolyhedron A b B ∩
        (split_cut_value A b ubar π0) ⁻¹' Set.Ici (1 : ℝ) := by
      rw [← hPB_eq, hcut_eq]

/-- For a row set `B` with unique supported multiplier `ubar` for `π` and a proper split hull,
a point belongs to the hull exactly when it satisfies the selected row inequalities and
the split-cut inequality defined by `ubar`. -/
theorem mem_split_hull_rowRestrictedPolyhedron_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m))
    (π : Fin n → ℤ)
    (π0 : ℤ)
    (ubar : Fin m → ℝ)
    (hubar : IsSupportedSplitRowMultiplier A π B ubar)
    (hB : B ∈ splitBasisFamily A π)
    (hproper : (rowRestrictedPolyhedron A b B)^(π, π0) ≠ rowRestrictedPolyhedron A b B)
    (x : Fin n → ℝ) :
    x ∈ (rowRestrictedPolyhedron A b B)^(π, π0) ↔
      x ∈ rowRestrictedPolyhedron A b B ∧ 1 ≤ split_cut_value A b ubar π0 x := by
  rw [split_hull_rowRestrictedPolyhedron_eq_inter_cut A b B π π0 ubar hubar hB hproper]
  simp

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
            exact dotProduct_restrictRows_eq_of_zero_off B u (fun i : Fin m ↦ A i j) hBasisData.2.2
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
      have huB_dot : u_B ⬝ᵥ b_B = u ⬝ᵥ b :=
        dotProduct_restrictRows_eq_of_zero_off B u b hBasisData.2.2
      have hcutRestricted :
          split_cut_value A_B b_B u_B s.π0 x =
            split_cut_value A b u s.π0 x :=
        split_cut_value_restrictRows_eq_of_zero_off A b B u s.π0 x hBasisData.2.2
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
