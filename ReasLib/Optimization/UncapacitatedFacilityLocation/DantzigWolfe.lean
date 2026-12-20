/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.UncapacitatedFacilityLocation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets

/-!
# Dantzig–Wolfe reformulation for simple plant location

Each column specifies a facility and a nonempty subset of customers. Summing the weights
of columns containing a customer recovers that customer's assignment at the facility.
The master constraints require binary column weights and bound each facility's total
column weight by its opening variable.

For fixed openings, every feasible binary assignment has a representation using one
column at each facility that serves customers. Conversely, feasible columns project to
a feasible assignment.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 8.5.
-/

public section

open scoped BigOperators

namespace SimplePlantLocation.DantzigWolfe

variable {m n : ℕ}

/-- The nonempty finite subsets of clients that index the Dantzig-Wolfe columns. -/
abbrev ClientSet (m : ℕ) :=
  {s : Finset (Fin m) // s.Nonempty}

/-- A Dantzig-Wolfe column family assigns a real weight to each facility site and each
nonempty subset of clients. -/
abbrev Columns (m n : ℕ) :=
  Fin n → ClientSet m → ℝ

/-- The incidence projection of a column family. The assignment entry at `(i, j)` is
the total weight of the columns at site `j` whose client subsets contain `i`. -/
@[expose] def assignment
    (lam : Columns m n) : Fin m → Fin n → ℝ :=
  fun i j ↦
    ∑ s,
      (if i ∈ s.1 then 1 else 0) * lam j s

/-- Evaluating the induced assignment matrix at `(i, j)` gives the sum of the column
weights at facility `j` multiplied by their incidence indicators for client `i`. -/
theorem assignment_apply
    (lam : Columns m n)
    (i : Fin m)
    (j : Fin n) :
    assignment lam i j =
      ∑ s, (if i ∈ s.1 then 1 else 0) * lam j s :=
  rfl

/-- The Dantzig-Wolfe master feasible set on pairs of opening vectors and column weights.
The weights are binary, the induced assignment is feasible at the given openings and covers
every client exactly once, and each site’s total column weight is at most its opening variable. -/
@[expose] def feasibleSet :
    Set ((Fin n → ℝ) × Columns m n) :=
  {xlam |
    (∀ j s, xlam.2 j s = 0 ∨ xlam.2 j s = 1) ∧
      assignment xlam.2 ∈
        SimplePlantLocation.assignmentsForOpenings xlam.1 ∧
      (∀ j, ∑ s, xlam.2 j s ≤ xlam.1 j)}

/-- Master membership is equivalent to binary column weights, feasibility of the induced
assignment at the given openings, and the sitewise bounds `∑_S λ_S^j ≤ x_j`. -/
theorem mem_feasibleSet_iff
    {xlam : (Fin n → ℝ) × Columns m n} :
    xlam ∈ feasibleSet ↔
      (∀ j s, xlam.2 j s = 0 ∨ xlam.2 j s = 1) ∧
        assignment xlam.2 ∈
          SimplePlantLocation.assignmentsForOpenings xlam.1 ∧
        (∀ j, ∑ s, xlam.2 j s ≤ xlam.1 j) :=
  Iff.rfl

/-- For any real assignment matrix `y`, `assignedClients y j` is the finite set of
clients whose entries at site `j` are equal to one. -/
@[expose] noncomputable def assignedClients
    (y : Fin m → Fin n → ℝ)
    (j : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i ↦ y i j = 1)

/-- For any real assignment matrix, the encoded weight at a site is one exactly for
the nonempty subset of clients whose entries there are one. If that set is empty, all
weights at the site are zero. -/
@[expose] noncomputable def columnsFromAssignment
    (y : Fin m → Fin n → ℝ) : Columns m n :=
  fun j s ↦ if s.1 = assignedClients y j then 1 else 0

/-- A client belongs to the encoded client set for a site exactly when the
corresponding assignment entry is one. -/
lemma mem_assignedClients_iff
    (y : Fin m → Fin n → ℝ)
    (i : Fin m)
    (j : Fin n) :
    i ∈ assignedClients y j ↔ y i j = 1 := by
  -- Unfold the filtered client set and reduce membership to the defining predicate.
  simp [assignedClients]

/-- In a feasible fixed-opening assignment, a site with a nonempty assigned-client
set has opening variable equal to one. -/
private lemma opening_eq_one_of_assignedClients_nonempty
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hy : y ∈ SimplePlantLocation.assignmentsForOpenings x)
    (j : Fin n)
    (hj : (assignedClients y j).Nonempty) :
    x j = 1 := by
  -- Extract one served client from the nonempty assigned-client set.
  rcases hj with ⟨i, hi⟩
  have hij : y i j = 1 := by
    rw [← mem_assignedClients_iff y i j]
    exact hi
  -- Convert the assignment certificate into the opening certificate using fixed-opening feasibility.
  exact
    SimplePlantLocation.opening_eq_one_of_assignment_eq_one hy hij

/-- The total encoded column weight at a site is one if the assigned-client set
is nonempty and zero otherwise, for any real assignment matrix. -/
lemma sum_columnsFromAssignment
    (y : Fin m → Fin n → ℝ)
    (j : Fin n) :
    ∑ s, columnsFromAssignment y j s = if (assignedClients y j).Nonempty then 1 else 0 := by
  classical
  by_cases hj : (assignedClients y j).Nonempty
  · let s0 : ClientSet m := ⟨assignedClients y j, hj⟩
    -- In the nonempty case, the sum has a single active subtype point.
    have hs0 : ∑ s, columnsFromAssignment y j s = columnsFromAssignment y j s0 := by
      refine Finset.sum_eq_single s0 ?_ ?_
      · intro s _ hs
        have hsNe : s.1 ≠ assignedClients y j := by
          intro hEq
          apply hs
          exact Subtype.ext hEq
        simp [columnsFromAssignment, hsNe]
      · simp
    rw [ite_eq_left hj]
    calc
      ∑ s, columnsFromAssignment y j s = columnsFromAssignment y j s0 := hs0
      _ = 1 := by simp [columnsFromAssignment, s0]
  · -- If no nonempty subset matches `assignedClients y j`, every column coefficient is zero.
    rw [ite_eq_right hj]
    refine Finset.sum_eq_zero ?_
    intro s hs
    have hsNe : s.1 ≠ assignedClients y j := by
      intro hEq
      apply hj
      rw [← hEq]
      exact s.2
    simp [columnsFromAssignment, hsNe]

/-- Projecting the encoded columns of an assignment that is feasible at the given
openings recovers the original assignment matrix. -/
lemma assignment_columnsFromAssignment
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ}
    (hy : y ∈ SimplePlantLocation.assignmentsForOpenings x) :
    assignment (columnsFromAssignment y) = y := by
  classical
  have hxy := (SimplePlantLocation.mem_assignmentsForOpenings_iff x).mp hy
  have hbinary := (SimplePlantLocation.mem_feasibleSet_iff.mp hxy).2.2.1
  -- Compare the reconstructed matrix and `y` entrywise.
  funext i
  funext j
  by_cases hj : (assignedClients y j).Nonempty
  · let s0 : ClientSet m := ⟨assignedClients y j, hj⟩
    have hs0 :
        assignment (columnsFromAssignment y) i j =
          (if i ∈ s0.1 then 1 else 0) * columnsFromAssignment y j s0 := by
      rw [assignment_apply]
      -- In the nonempty branch, only the column indexed by `assignedClients y j` survives.
      refine Finset.sum_eq_single s0 ?_ ?_
      · intro s _ hs
        have hsNe : s.1 ≠ assignedClients y j := by
          intro hEq
          apply hs
          exact Subtype.ext hEq
        simp [columnsFromAssignment, hsNe]
      · simp
    rcases hbinary i j with hij | hij
    · have hiNotMem : i ∉ assignedClients y j := by
        intro hiMem
        have hiEq : y i j = 1 := (mem_assignedClients_iff y i j).mp hiMem
        exact zero_ne_one (hij.symm.trans hiEq)
      calc
        assignment (columnsFromAssignment y) i j =
            (if i ∈ s0.1 then 1 else 0) * columnsFromAssignment y j s0 := hs0
        _ = 0 := by simp [s0, columnsFromAssignment, hiNotMem]
        _ = y i j := hij.symm
    · have hiMem : i ∈ assignedClients y j := by
        rw [mem_assignedClients_iff]
        exact hij
      calc
        assignment (columnsFromAssignment y) i j =
            (if i ∈ s0.1 then 1 else 0) * columnsFromAssignment y j s0 := hs0
        _ = 1 := by simp [s0, columnsFromAssignment, hiMem]
        _ = y i j := hij.symm
  · have hsumZero :
      assignment (columnsFromAssignment y) i j = 0 := by
      rw [assignment_apply]
      -- If no subset is active for site `j`, every summand is zero.
      refine Finset.sum_eq_zero ?_
      intro s hs
      have hsNe : s.1 ≠ assignedClients y j := by
        intro hEq
        apply hj
        rw [← hEq]
        exact s.2
      simp [columnsFromAssignment, hsNe]
    rcases hbinary i j with hij | hij
    · exact hsumZero.trans hij.symm
    · have hiMem : i ∈ assignedClients y j := by
        rw [mem_assignedClients_iff]
        exact hij
      exact False.elim (hj ⟨i, hiMem⟩)

/-- A binary simple plant location point is feasible exactly when it is the
projection of a feasible Dantzig-Wolfe master point at the same openings. The master covers
each client once, bounds the total column weight at site `j` by `x j`, and recovers each
assignment entry by summing the weights of subsets containing that client. -/
theorem mem_feasibleSet_iff_exists_columns
    {x : Fin n → ℝ}
    {y : Fin m → Fin n → ℝ} :
    (y, x) ∈ SimplePlantLocation.feasibleSet m n ↔
      ∃ lam : Columns m n,
        (x, lam) ∈ feasibleSet ∧
          y = assignment lam := by
  constructor
  · intro hxy
    rcases (SimplePlantLocation.mem_feasibleSet_iff.mp hxy) with
      ⟨_, _, _, hxBinary⟩
    have hy : y ∈ SimplePlantLocation.assignmentsForOpenings x := by
      exact (SimplePlantLocation.mem_assignmentsForOpenings_iff x).mpr hxy
    refine ⟨columnsFromAssignment y, ?_, ?_⟩
    · rw [mem_feasibleSet_iff]
      refine ⟨?_, ?_, ?_⟩
      · -- The one-hot column family is binary by construction.
        intro j s
        by_cases hs : s.1 = assignedClients y j
        · right
          simp [columnsFromAssignment, hs]
        · left
          simp [columnsFromAssignment, hs]
      · -- Transport feasibility of the induced assignment through the reconstruction lemma.
        simpa [assignment_columnsFromAssignment hy] using hy
      · intro j
        rw [sum_columnsFromAssignment y j]
        by_cases hj : (assignedClients y j).Nonempty
        · -- A nonempty served set forces the corresponding site to be open.
          simp [hj, opening_eq_one_of_assignedClients_nonempty hy j hj]
        · -- Otherwise the master column sum is zero, so only `0 ≤ x j` is needed.
          have hxNonneg : 0 ≤ x j := by
            rcases hxBinary j with hxj | hxj
            · exact hxj.ge
            · rw [show x j = 1 from hxj]
              exact zero_le_one
          simpa [hj] using hxNonneg
    · -- The reconstructed DW assignment is exactly the original assignment matrix.
      symm
      exact assignment_columnsFromAssignment hy
  · intro hdw
    rcases hdw with ⟨lam, hlam, rfl⟩
    rcases (mem_feasibleSet_iff.mp hlam) with
      ⟨_, hassign, _⟩
    -- The reverse implication is immediate from the master-system feasibility clause.
    exact (SimplePlantLocation.mem_assignmentsForOpenings_iff x).mp hassign

end SimplePlantLocation.DantzigWolfe
