/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import ReasLib.Optimization.LinearProgramming.StrictFeasibility
import Mathlib.Tactic.Linarith

/-!
# Implicit equalities in linear inequality systems

An implicit equality is a row that is tight at every feasible point.
Replacing these rows by equations and retaining the other inequalities
preserves the feasible set. If that set is nonempty, it contains a point
strictly satisfying every remaining row.

Every recession direction of a nonempty feasible set lies in the kernel
of each implicit equality row.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 3.7.
-/

open scoped Matrix

public section

/-- An inequality indexed by `i` in the system `A *ᵥ x ≤ b` is an
implicit equality if every solution of the system satisfies it with equality. -/
@[expose] def is_implicit_equality
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : Fin m) : Prop :=
  ∀ ⦃x : Fin n → ℝ⦄, A *ᵥ x ≤ b → (A *ᵥ x) i = b i

/-- A row is an implicit equality exactly when the feasible set is contained in
the row’s equality locus. -/
theorem is_implicit_equality_iff_matrix_polyhedron_subset_hyperplane
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : Fin m) :
    is_implicit_equality A b i ↔
      primal_feasible_region A b ⊆ {x : Fin n → ℝ | (A *ᵥ x) i = b i} := by
  constructor
  · intro hi x hx
    exact hi ((mem_primal_feasible_region_iff A b x).1 hx)
  · intro hi x hx
    exact hi ((mem_primal_feasible_region_iff A b x).2 hx)

/-- The indices of the implicit equalities in the system
`A *ᵥ x ≤ b`. -/
@[expose] def implicit_equality_indices
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin m) :=
  {i | is_implicit_equality A b i}

/-- Membership in `implicit_equality_indices A b` means that the indexed inequality is implicit. -/
theorem mem_implicit_equality_indices_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : Fin m) :
    i ∈ implicit_equality_indices A b ↔ is_implicit_equality A b i := by
  rfl

/-- The indices of the remaining, non-implicit inequalities in the
system `A *ᵥ x ≤ b`. -/
@[expose] def remaining_inequality_indices
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin m) :=
  (implicit_equality_indices A b)ᶜ

/-- Membership in `remaining_inequality_indices A b` means that the indexed inequality is not an
implicit equality. -/
theorem mem_remaining_inequality_indices_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : Fin m) :
    i ∈ remaining_inequality_indices A b ↔ ¬ is_implicit_equality A b i := by
  rfl

/-- The subsystem matrix obtained by restricting `A` to the rows indexed by the implicit
equalities. -/
abbrev implicit_equality_matrix
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    Matrix {i // i ∈ implicit_equality_indices A b} (Fin n) ℝ :=
  A.submatrix Subtype.val id

/-- The right-hand side obtained by restricting `b` to the implicit equalities. -/
abbrev implicit_equality_rhs
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    {i // i ∈ implicit_equality_indices A b} → ℝ :=
  b ∘ Subtype.val

/-- The subsystem matrix obtained by restricting `A` to the remaining inequalities. -/
abbrev remaining_inequality_matrix
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    Matrix {i // i ∈ remaining_inequality_indices A b} (Fin n) ℝ :=
  A.submatrix Subtype.val id

/-- The right-hand side obtained by restricting `b` to the remaining inequalities. -/
abbrev remaining_inequality_rhs
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    {i // i ∈ remaining_inequality_indices A b} → ℝ :=
  b ∘ Subtype.val

/-- The implicit-equality subsystem matrix has the same row entries as `A` on its
restricted index type. -/
theorem implicit_equality_matrix_apply
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : {i // i ∈ implicit_equality_indices A b})
    (j : Fin n) :
    implicit_equality_matrix A b i j = A i.1 j := by
  rfl

/-- The implicit-equality right-hand side has the same entries as `b` on its restricted
index type. -/
theorem implicit_equality_rhs_apply
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : {i // i ∈ implicit_equality_indices A b}) :
    implicit_equality_rhs A b i = b i.1 := by
  rfl

/-- The remaining-inequality subsystem matrix has the same row entries as `A` on its restricted
index type. -/
theorem remaining_inequality_matrix_apply
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : {i // i ∈ remaining_inequality_indices A b})
    (j : Fin n) :
    remaining_inequality_matrix A b i j = A i.1 j := by
  rfl

/-- The remaining-inequality right-hand side has the same entries as `b` on its restricted index
type. -/
theorem remaining_inequality_rhs_apply
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : {i // i ∈ remaining_inequality_indices A b}) :
    remaining_inequality_rhs A b i = b i.1 := by
  rfl

/-- Evaluating the implicit-equality subsystem on a
restricted row agrees with evaluating the original system on the underlying row. -/
theorem implicit_equality_mulVec_apply
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ)
    (i : {i // i ∈ implicit_equality_indices A b}) :
    (implicit_equality_matrix A b *ᵥ x) i = (A *ᵥ x) i.1 := by
  rfl

/-- Evaluating the remaining-inequality subsystem on a
restricted row agrees with evaluating the original system on the underlying row. -/
theorem remaining_inequality_mulVec_apply
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x : Fin n → ℝ)
    (i : {i // i ∈ remaining_inequality_indices A b}) :
    (remaining_inequality_matrix A b *ᵥ x) i = (A *ᵥ x) i.1 := by
  rfl

/-- The feasible set of `A *ᵥ x ≤ b` consists of the points satisfying both the
implicit-equality and remaining subsystems as inequalities. -/
theorem primal_feasible_region_eq_implicit_and_remaining_subsystems
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    primal_feasible_region A b =
      {x : Fin n → ℝ |
        implicit_equality_matrix A b *ᵥ x ≤ implicit_equality_rhs A b ∧
        remaining_inequality_matrix A b *ᵥ x ≤ remaining_inequality_rhs A b} := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro i
      simpa [implicit_equality_mulVec_apply, implicit_equality_rhs_apply] using
        hx i.1
    · intro i
      simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using
        hx i.1
  · intro hx
    simp only [Set.mem_ofPred_eq] at hx
    change A *ᵥ x ≤ b
    intro i
    by_cases hi : i ∈ implicit_equality_indices A b
    · simpa [implicit_equality_mulVec_apply, implicit_equality_rhs_apply] using hx.1 ⟨i, hi⟩
    · have hi' : i ∈ remaining_inequality_indices A b := hi
      simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using hx.2 ⟨i, hi'⟩

/-- The feasible set of `A *ᵥ x ≤ b` consists of the points satisfying the
implicit-equality subsystem as equations and the remaining subsystem as inequalities. -/
theorem primal_feasible_region_eq_implicit_eq_and_remaining_subsystems
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    primal_feasible_region A b =
      {x : Fin n → ℝ |
        implicit_equality_matrix A b *ᵥ x = implicit_equality_rhs A b ∧
        remaining_inequality_matrix A b *ᵥ x ≤ remaining_inequality_rhs A b} := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    simp only [Set.mem_ofPred_eq]
    constructor
    · funext i
      rw [implicit_equality_mulVec_apply, implicit_equality_rhs_apply]
      exact (mem_implicit_equality_indices_iff A b i.1).1 i.2
        hx
    · intro i
      simpa [remaining_inequality_mulVec_apply, remaining_inequality_rhs_apply] using
        hx i.1
  · intro hx
    simp only [Set.mem_ofPred_eq] at hx
    have hx' :
        x ∈ {x : Fin n → ℝ |
          implicit_equality_matrix A b *ᵥ x ≤ implicit_equality_rhs A b ∧
          remaining_inequality_matrix A b *ᵥ x ≤ remaining_inequality_rhs A b} := by
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro i
        exact le_of_eq <| by simpa using congrArg (fun f ↦ f i) hx.1
      · exact hx.2
    rw [primal_feasible_region_eq_implicit_and_remaining_subsystems A b]
    exact hx'

/-- For each remaining row `i`, some feasible point satisfies `(A *ᵥ x) i < b i`. -/
theorem exists_mem_polyhedron_le_set_lt_of_mem_remaining_inequality_indices
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (i : Fin m)
    (hi : i ∈ remaining_inequality_indices A b) :
    ∃ x : Fin n → ℝ, x ∈ primal_feasible_region A b ∧ (A *ᵥ x) i < b i := by
  classical
  have hnot_implicit : ¬ is_implicit_equality A b i := by
    exact (mem_remaining_inequality_indices_iff A b i).1 hi
  have hwitness :
      ∃ x : Fin n → ℝ, A *ᵥ x ≤ b ∧ (A *ᵥ x) i ≠ b i := by
    by_contra hwitness
    apply hnot_implicit
    intro x hx
    by_contra hneq
    exact hwitness ⟨x, hx, hneq⟩
  rcases hwitness with ⟨x, hx, hneq⟩
  refine ⟨x, hx, ?_⟩
  exact lt_of_le_of_ne (hx i) hneq

/-- A nonempty primal feasible region contains a point satisfying every remaining
inequality strictly, where remaining rows are those that are not implicit equalities. -/
theorem exists_mem_polyhedron_le_set_strict_on_remaining_inequality_indices
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    ∃ x ∈ primal_feasible_region A b,
      ∀ i ∈ remaining_inequality_indices A b, (A *ᵥ x) i < b i := by
  classical
  let I_lt : Finset (Fin m) := Finset.univ.filter (fun i ↦ i ∈ remaining_inequality_indices A b)
  have h_strict :
      ∀ i ∈ I_lt, ∃ x ∈ primal_feasible_region A b, (A *ᵥ x) i < b i := by
    intro i hi
    have hi' : i ∈ remaining_inequality_indices A b := by
      simpa [I_lt] using hi
    exact exists_mem_polyhedron_le_set_lt_of_mem_remaining_inequality_indices A b i hi'
  rcases
      exists_mem_polyhedron_le_set_strict_on_finset A b I_lt h_nonempty h_strict with
    ⟨x, hx, hx_strict⟩
  refine ⟨x, hx, ?_⟩
  intro i hi
  have hi' : i ∈ I_lt := by
    simpa [I_lt] using hi
  exact hx_strict i hi'

/-- An infeasible system has no remaining inequalities because every row is vacuously tight. -/
theorem remaining_inequality_indices_eq_empty_of_polyhedron_le_set_eq_empty
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP : primal_feasible_region A b = (∅ : Set (Fin n → ℝ))) :
    remaining_inequality_indices A b = (∅ : Set (Fin m)) := by
  ext i
  constructor
  · intro hi
    rw [Set.mem_empty_iff_false]
    rcases
        exists_mem_polyhedron_le_set_lt_of_mem_remaining_inequality_indices
          A b i hi with
      ⟨x, hx, _⟩
    exact by rwa [hP] at hx
  · intro hi
    simp at hi

/-- Every implicit equality row of a nonempty primal feasible region vanishes on each
recession direction. The row takes the same value at a feasible point and its translate
by the direction. -/
lemma mulVec_row_eq_zero_of_mem_implicit_equality_indices
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : Set.Nonempty (primal_feasible_region A b))
    {i : Fin m}
    (hi : i ∈ implicit_equality_indices A b)
    {r : Fin n → ℝ}
    (hr : r ∈ recessionCone ℝ (primal_feasible_region A b)) :
    (A *ᵥ r) i = 0 := by
  rcases h_nonempty with ⟨x, hx⟩
  have hi' : is_implicit_equality A b i := (mem_implicit_equality_indices_iff A b i).1 hi
  rw [mem_recessionCone_iff] at hr
  have hx_eq : (A *ᵥ x) i = b i := hi' ((mem_primal_feasible_region_iff A b x).1 hx)
  have hxr : A *ᵥ (x + r) ≤ b := by
    have hmem : x + (1 : ℝ) • r ∈ primal_feasible_region A b := hr hx 1 zero_le_one
    simpa using (mem_primal_feasible_region_iff A b _).1 hmem
  have hxr_eq : (A *ᵥ (x + r)) i = b i := hi' hxr
  have hsum : (A *ᵥ (x + r)) i = (A *ᵥ x) i + (A *ᵥ r) i := by
    rw [Matrix.mulVec_add]
    simp
  linarith

/-- For a nonempty primal feasible region, the implicit equality indices are contained
in the set of rows whose evaluations vanish on every recession direction. -/
theorem implicit_equality_indices_subset_recessionFixedRows
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (h_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    implicit_equality_indices A b ⊆ recessionFixedRows A b := by
  intro i hi
  apply (mem_recessionFixedRows_iff A b).2
  intro r hr
  exact mulVec_row_eq_zero_of_mem_implicit_equality_indices A b h_nonempty hi hr
