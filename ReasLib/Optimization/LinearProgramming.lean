/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.PNat.Defs
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Ring.Basic

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Matrix formulations of linear programs

This module defines the feasible region of a finite system `A *ᵥ x ≤ b`
and its variants with equality constraints, nonnegative variables, or rational
data. It describes containment by validity of each target row and shows how
to encode nonnegativity by appending negative identity rows.

It also defines primal and dual objective-value sets, optimal solutions for
nonnegative programs, and lifted systems with auxiliary variables. Evaluating
the row slacks at a family of points gives a slack matrix whose homogenized
factorization bounds its rank by the ambient dimension plus one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Sections 1.3, 3.3, and 4.10.
-/

open scoped Matrix

public section

/-- The primal feasible region `{x | A *ᵥ x ≤ b}` for a finite real matrix system. -/
@[expose] def primal_feasible_region {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b}

/-- Membership in the primal feasible region is the coordinatewise inequality `A *ᵥ x ≤ b`. -/
theorem mem_primal_feasible_region_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    x ∈ primal_feasible_region A b ↔ A *ᵥ x ≤ b := by
  rfl

/-- The feasible region of a finite real matrix inequality system is convex. -/
theorem convex_primal_feasible_region {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    Convex ℝ (primal_feasible_region A b) := by
  intro x hx y hy a c ha hc hac
  -- Rewrite convex combinations directly through the defining matrix inequalities.
  rw [mem_primal_feasible_region_iff] at hx hy ⊢
  intro i
  calc
    (A *ᵥ (a • x + c • y)) i = a * (A *ᵥ x) i + c * (A *ᵥ y) i := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    _ ≤ a * b i + c * b i := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = b i := by rw [← add_mul, hac, one_mul]

/-- The slack vector `b - A *ᵥ x` of a finite real matrix system is affine along a line. -/
theorem primal_slack_lineMap {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (x y : Fin n → ℝ)
    (t : ℝ) :
    b - A *ᵥ (AffineMap.lineMap x y t) =
      (1 - t) • (b - A *ᵥ x) + t • (b - A *ᵥ y) := by
  -- Push the matrix action through the affine combination, then collect the rowwise slacks.
  calc
    b - A *ᵥ (AffineMap.lineMap x y t)
        = b - ((1 - t) • (A *ᵥ x) + t • (A *ᵥ y)) := by
            rw [AffineMap.lineMap_apply_module, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_smul]
    _ = (1 - t) • (b - A *ᵥ x) + t • (b - A *ᵥ y) := by
          ext i
          simp
          ring

namespace primal_feasible_region

/-- The feasible region of `A *ᵥ x ≤ b` is contained in that of `C *ᵥ x ≤ d` exactly when
each row inequality of `C *ᵥ x ≤ d` is valid on the feasible region of `A *ᵥ x ≤ b`. -/
theorem subset_iff_rowwise
    {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ) :
    primal_feasible_region A b ⊆ primal_feasible_region C d ↔
      ∀ i : Fin p, ∀ ⦃x : Fin n → ℝ⦄, x ∈ primal_feasible_region A b →
        (C *ᵥ x) i ≤ d i := by
  constructor
  · intro hsubset i x hx
    exact ((mem_primal_feasible_region_iff C d x).mp (hsubset hx)) i
  · intro hrowwise x hx
    exact (mem_primal_feasible_region_iff C d x).mpr (fun i => hrowwise i hx)

/-- The feasible regions of `A *ᵥ x ≤ b` and `C *ᵥ x ≤ d` are equal exactly when every row
inequality of each system is valid on the feasible region of the other system. -/
theorem eq_iff_mutual_rowwise
    {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (d : Fin p → ℝ) :
    primal_feasible_region A b = primal_feasible_region C d ↔
      (∀ i : Fin p, ∀ ⦃x : Fin n → ℝ⦄, x ∈ primal_feasible_region A b →
        (C *ᵥ x) i ≤ d i) ∧
      (∀ i : Fin m, ∀ ⦃x : Fin n → ℝ⦄, x ∈ primal_feasible_region C d →
        (A *ᵥ x) i ≤ b i) := by
  constructor
  · intro hEq
    constructor
    · exact (subset_iff_rowwise A b C d).mp hEq.subset
    · exact (subset_iff_rowwise C d A b).mp hEq.symm.subset
  · rintro ⟨hCrows, hArows⟩
    apply Set.Subset.antisymm
    · exact (subset_iff_rowwise A b C d).mpr hCrows
    · exact (subset_iff_rowwise C d A b).mpr hArows

end primal_feasible_region

/-- The mixed polyhedron cut out by `A *ᵥ x ≤ b` and `C *ᵥ x = d`. -/
@[expose] def mixed_constraint_polyhedron {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ) :
    Set (Fin n → ℝ) :=
  {x | A *ᵥ x ≤ b ∧ C *ᵥ x = d}

/-- Membership in `mixed_constraint_polyhedron` means satisfying the inequality subsystem
`A *ᵥ x ≤ b` and the equality subsystem `C *ᵥ x = d`. -/
theorem mem_mixed_constraint_polyhedron {m p n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (d : Fin p → ℝ)
    (x : Fin n → ℝ) :
    x ∈ mixed_constraint_polyhedron A b C d ↔ A *ᵥ x ≤ b ∧ C *ᵥ x = d :=
  Iff.rfl

/-- The subset of `ℝ^n` cut out by a rational inequality system after coercing the data to `ℝ`. -/
abbrev rational_matrix_polyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) : Set (Fin n → ℝ) :=
  primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))

/-- Membership in `rational_matrix_polyhedron A b` is the corresponding real inequality system. -/
theorem mem_rational_matrix_polyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℝ) :
    x ∈ rational_matrix_polyhedron A b ↔
      (A.map (Rat.castHom ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ) :=
  mem_primal_feasible_region_iff (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) x

namespace RationalMatrixPolyhedron

variable {m n : ℕ}

/-- After casting to `ℝ`, evaluating the uniformly scaled matrix on a
vector `x` multiplies the original row value by `k⁻¹`. -/
lemma pnat_inv_smul_mulVec_apply
    (A : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℝ) (k : ℕ+) (i : Fin m) :
    ((((k : ℚ)⁻¹ • A).map (Rat.castHom ℝ) *ᵥ x) i) =
      (((k : ℚ)⁻¹ : ℝ) * (((A.map (Rat.castHom ℝ)) *ᵥ x) i)) := by
  -- Cast the scaled matrix entrywise to `ℝ`, then pull the common scalar through `mulVec`.
  rw [show (((k : ℚ)⁻¹ • A).map (Rat.castHom ℝ)) =
      (((k : ℚ)⁻¹ : ℝ) • A.map (Rat.castHom ℝ)) by
        ext r c
        simp [Matrix.map_apply]]
  simp [Matrix.smul_mulVec, Pi.smul_apply]

/-- After casting to `ℝ`, the uniformly scaled right-hand side equals
the original right-hand side multiplied by `k⁻¹`. -/
lemma pnat_inv_smul_rhs_apply
    (b : Fin m → ℚ) (k : ℕ+) (i : Fin m) :
    ((((k : ℚ)⁻¹) • b) i : ℝ) = (((k : ℚ)⁻¹ : ℝ) * (b i : ℝ)) := by
  -- The right-hand side is a pointwise scalar multiple, so evaluation exposes the same factor.
  simp [Pi.smul_apply]

/-- Scaling every inequality by the same positive rational leaves the
feasible polyhedron unchanged. -/
lemma pnat_inv_smul_eq
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (k : ℕ+) :
    rational_matrix_polyhedron (((k : ℚ)⁻¹) • A) (((k : ℚ)⁻¹) • b) =
      rational_matrix_polyhedron A b := by
  ext x
  rw [mem_rational_matrix_polyhedron, mem_rational_matrix_polyhedron]
  have hk_pos : 0 < (((k : ℚ)⁻¹ : ℝ)) := by positivity
  constructor
  · intro hx i
    have hxi := hx i
    change _ ≤ ((((k : ℚ)⁻¹) • b) i : ℝ) at hxi
    rw [pnat_inv_smul_mulVec_apply, pnat_inv_smul_rhs_apply] at hxi
    exact (mul_le_mul_iff_right₀ hk_pos).mp hxi
  · intro hx i
    change _ ≤ ((((k : ℚ)⁻¹) • b) i : ℝ)
    rw [pnat_inv_smul_mulVec_apply, pnat_inv_smul_rhs_apply]
    exact (mul_le_mul_iff_right₀ hk_pos).mpr (hx i)

end RationalMatrixPolyhedron

namespace LinearProgramming

/-- The specified real matrix `A` and right-hand side `b` of a linear inequality
system are casts of rational data. -/
@[expose] def HasRationalData
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Prop :=
  ∃ Aq : Matrix (Fin m) (Fin n) ℚ, ∃ bq : Fin m → ℚ,
    A = Aq.map (Rat.castHom ℝ) ∧
      b = fun i ↦ (bq i : ℝ)

/-- Rational data for a real linear inequality system amount to a rational matrix and a
rational right-hand side whose casts recover `A` and `b`. -/
theorem hasRationalData_iff
    {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} :
    HasRationalData A b ↔
      ∃ Aq : Matrix (Fin m) (Fin n) ℚ, ∃ bq : Fin m → ℚ,
        A = Aq.map (Rat.castHom ℝ) ∧
          b = fun i ↦ (bq i : ℝ) :=
  Iff.rfl

end LinearProgramming

/-- The nonnegative linear polyhedron `{x | A *ᵥ x ≤ b, x ≥ 0}` attached to real data `(A, b)`. -/
@[expose] def nonnegativePolyhedronLe {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  primal_feasible_region A b ∩ Set.Ici (0 : Fin n → ℝ)

/-- Membership in the nonnegative linear polyhedron is equivalent to satisfying
`A *ᵥ x ≤ b` and coordinatewise nonnegativity `0 ≤ x`. -/
theorem mem_nonnegativePolyhedronLe_iff
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ nonnegativePolyhedronLe A b ↔ A *ᵥ x ≤ b ∧ 0 ≤ x := by
  simp only [nonnegativePolyhedronLe, Set.mem_inter_iff, mem_primal_feasible_region_iff, Set.mem_Ici]

namespace LinearProgramming

/-- Appending the rows of the negative identity to a matrix encodes the coordinatewise
nonnegativity constraints in the same inequality system. -/
abbrev nonnegativePresentationMatrix
    {r n : ℕ}
    (A₂ : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin (r + n)) (Fin n) ℝ :=
  (Matrix.fromRows A₂ (-(1 : Matrix (Fin n) (Fin n) ℝ))).submatrix
    finSumFinEquiv.symm (Equiv.refl _)

/-- The right-hand side of the nonnegative presentation appends a block of zeros for the
negative identity rows. -/
abbrev nonnegativePresentationRhs
    {r n : ℕ}
    (b₂ : Fin r → ℝ) :
    Fin (r + n) → ℝ :=
  Sum.elim b₂ (fun _ ↦ 0) ∘ finSumFinEquiv.symm

/-- The primal region with the negative identity rows appended contains exactly the nonnegative
points satisfying the original matrix inequalities. -/
lemma mem_nonnegativePresentation_iff
    {r n : ℕ}
    (A₂ : Matrix (Fin r) (Fin n) ℝ)
    (b₂ : Fin r → ℝ)
    (x : Fin n → ℝ) :
    x ∈ primal_feasible_region (nonnegativePresentationMatrix A₂) (nonnegativePresentationRhs b₂) ↔
      x ∈ nonnegativePolyhedronLe A₂ b₂ := by
  let Araw : Matrix (Fin r ⊕ Fin n) (Fin n) ℝ :=
    Matrix.fromRows A₂ (-(1 : Matrix (Fin n) (Fin n) ℝ))
  have hmul :=
    Matrix.submatrix_mulVec_equiv Araw x finSumFinEquiv.symm (Equiv.refl _)
  rw [mem_primal_feasible_region_iff (nonnegativePresentationMatrix A₂)
    (nonnegativePresentationRhs b₂) x, mem_nonnegativePolyhedronLe_iff]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro i
      have hrow := hx (finSumFinEquiv (Sum.inl i))
      have hEq :
          (nonnegativePresentationMatrix A₂ *ᵥ x) (finSumFinEquiv (Sum.inl i)) =
            (Araw *ᵥ x) (Sum.inl i) := by
        simpa [nonnegativePresentationMatrix, Araw] using congrFun hmul (finSumFinEquiv (Sum.inl i))
      have hRhs :
          nonnegativePresentationRhs (r := r) (n := n) b₂ (finSumFinEquiv (Sum.inl i)) = b₂ i := by
        simp [nonnegativePresentationRhs]
      rw [hEq, hRhs] at hrow
      simpa [Araw, Matrix.fromRows_mulVec] using hrow
    · intro j
      have hrow := hx (finSumFinEquiv (Sum.inr j))
      have hEq :
          (nonnegativePresentationMatrix A₂ *ᵥ x) (finSumFinEquiv (Sum.inr j)) =
            (Araw *ᵥ x) (Sum.inr j) := by
        simpa [nonnegativePresentationMatrix, Araw] using congrFun hmul (finSumFinEquiv (Sum.inr j))
      have hRhs :
          nonnegativePresentationRhs (r := r) (n := n) b₂ (finSumFinEquiv (Sum.inr j)) = 0 := by
        simp [nonnegativePresentationRhs]
      rw [hEq, hRhs] at hrow
      have hneg : -x j ≤ 0 := by
        simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec] using hrow
      exact neg_nonpos.mp hneg
  · rintro ⟨hxA, hxNonneg⟩
    intro row
    rcases hsplit : finSumFinEquiv.symm row with i | j
    · have hr : row = finSumFinEquiv (Sum.inl i) := by
        simpa [hsplit] using (finSumFinEquiv.apply_symm_apply row).symm
      rw [hr]
      have hrow :
          (nonnegativePresentationMatrix A₂ *ᵥ x) (finSumFinEquiv (Sum.inl i)) ≤
            nonnegativePresentationRhs (r := r) (n := n) b₂ (finSumFinEquiv (Sum.inl i)) := by
        have hEq :
            (nonnegativePresentationMatrix A₂ *ᵥ x) (finSumFinEquiv (Sum.inl i)) =
              (Araw *ᵥ x) (Sum.inl i) := by
          simpa [nonnegativePresentationMatrix, Araw] using
            congrFun hmul (finSumFinEquiv (Sum.inl i))
        have hRhs :
            nonnegativePresentationRhs (r := r) (n := n) b₂ (finSumFinEquiv (Sum.inl i)) = b₂ i := by
          simp [nonnegativePresentationRhs]
        rw [hEq, hRhs]
        simpa [Araw, Matrix.fromRows_mulVec] using hxA i
      exact hrow
    · have hr : row = finSumFinEquiv (Sum.inr j) := by
        simpa [hsplit] using (finSumFinEquiv.apply_symm_apply row).symm
      rw [hr]
      have hrow :
          (nonnegativePresentationMatrix A₂ *ᵥ x) (finSumFinEquiv (Sum.inr j)) ≤
            nonnegativePresentationRhs (r := r) (n := n) b₂ (finSumFinEquiv (Sum.inr j)) := by
        have hEq :
            (nonnegativePresentationMatrix A₂ *ᵥ x) (finSumFinEquiv (Sum.inr j)) =
              (Araw *ᵥ x) (Sum.inr j) := by
          simpa [nonnegativePresentationMatrix, Araw] using
            congrFun hmul (finSumFinEquiv (Sum.inr j))
        have hRhs :
            nonnegativePresentationRhs (r := r) (n := n) b₂ (finSumFinEquiv (Sum.inr j)) = 0 := by
          simp [nonnegativePresentationRhs]
        rw [hEq, hRhs]
        have hneg : -x j ≤ 0 := neg_nonpos.mpr (hxNonneg j)
        simpa [Araw, Matrix.fromRows_mulVec, Matrix.neg_mulVec] using hneg
      exact hrow

/-- A nonnegative matrix polyhedron equals the ordinary primal region formed by appending
negative identity rows with zero right-hand sides. -/
lemma nonnegativePresentation_eq
    {r n : ℕ}
    (A₂ : Matrix (Fin r) (Fin n) ℝ)
    (b₂ : Fin r → ℝ) :
    primal_feasible_region (nonnegativePresentationMatrix A₂) (nonnegativePresentationRhs b₂) =
      nonnegativePolyhedronLe A₂ b₂ := by
  ext x
  exact mem_nonnegativePresentation_iff A₂ b₂ x

end LinearProgramming

/-- The feasible region of the standard-form linear program
`max {c ⬝ᵥ x | A *ᵥ x ≤ b, x ≥ 0}`. -/
abbrev linear_programming_feasible_set {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  nonnegativePolyhedronLe A b

/-- The standard-form feasible set is definitionally the nonnegative linear polyhedron
cut out by `A *ᵥ x ≤ b` and `0 ≤ x`. -/
theorem linear_programming_feasible_set.eq_nonnegativePolyhedronLe {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    linear_programming_feasible_set A b = nonnegativePolyhedronLe A b :=
  rfl

/-- A vector is feasible for the standard-form linear program exactly when it satisfies
`A *ᵥ x ≤ b` and coordinatewise nonnegativity `0 ≤ x`. -/
theorem mem_linear_programming_feasible_set_iff
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ linear_programming_feasible_set A b ↔ A *ᵥ x ≤ b ∧ 0 ≤ x :=
  mem_nonnegativePolyhedronLe_iff

/-- The dual feasible region `{u | u ᵥ* A = c ∧ 0 ≤ u}` for a finite real matrix system. -/
def dual_feasible_region {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {u | u ᵥ* A = c ∧ 0 ≤ u}

/-- Membership in the dual feasible region is the matrix equality and coordinatewise nonnegativity condition. -/
theorem mem_dual_feasible_region_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (u : Fin m → ℝ) :
    u ∈ dual_feasible_region A c ↔ u ᵥ* A = c ∧ 0 ≤ u := by
  rfl

/-- The set of primal objective values `c ⬝ᵥ x` attained on the primal feasible region. -/
def primal_objective_values {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : Set ℝ :=
  (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) '' primal_feasible_region A b

/-- The set of dual objective values `u ⬝ᵥ b` attained on the dual feasible region. -/
def dual_objective_values {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : Set ℝ :=
  (fun u : Fin m → ℝ ↦ u ⬝ᵥ b) '' dual_feasible_region A c

/-- Conditional equality of primal and dual optimal values when both feasible regions are nonempty. -/
def linear_programming_strong_duality {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  Set.Nonempty (primal_feasible_region A b) →
    Set.Nonempty (dual_feasible_region A c) →
      sSup (primal_objective_values A b c) = sInf (dual_objective_values A b c)

/-- Strong duality unfolds to equality of the primal and dual optimal values under feasibility. -/
theorem linear_programming_strong_duality_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    linear_programming_strong_duality A b c ↔
      (Set.Nonempty (primal_feasible_region A b) →
        Set.Nonempty (dual_feasible_region A c) →
          sSup (primal_objective_values A b c) = sInf (dual_objective_values A b c)) := by
  rfl

namespace LinearProgramming

variable {m n : ℕ}

/-- The set of objective values attained by feasible points of the standard-form
linear programming problem with data `(A, b, c)`, using the canonical objective `x ↦ c ⬝ᵥ x`. -/
@[expose] def objectiveValues
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ) : Set ℝ :=
  (c ⬝ᵥ ·) '' linear_programming_feasible_set A b

/-- `objectiveValues A b c` is definitionally the image of the feasible region
under the canonical dot-product objective `x ↦ c ⬝ᵥ x`. -/
theorem objectiveValues_def
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ) :
    objectiveValues A b c = (c ⬝ᵥ ·) '' linear_programming_feasible_set A b :=
  rfl

/-- Membership in `objectiveValues A b c` means that the value is attained by
some feasible vector. -/
theorem mem_objectiveValues_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (r : ℝ) :
    r ∈ objectiveValues A b c ↔
      ∃ x : Fin n → ℝ,
        x ∈ linear_programming_feasible_set A b ∧ c ⬝ᵥ x = r := by
  rfl

/-- Every feasible point contributes its attained dot-product value to
`objectiveValues A b c`. -/
theorem objectiveValue_mem_objectiveValues
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hx : x ∈ linear_programming_feasible_set A b) :
    c ⬝ᵥ x ∈ objectiveValues A b c := by
  exact (mem_objectiveValues_iff A b c (c ⬝ᵥ x)).2 ⟨x, hx, rfl⟩

/-- A vector `x` solves the standard-form linear program with data `(A, b, c)` when it is feasible
and its objective value is the greatest attained value. -/
@[expose] def isOptimalSolution
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ∈ linear_programming_feasible_set A b ∧
    IsGreatest (objectiveValues A b c) (c ⬝ᵥ x)

/-- The optimal-solution predicate unfolds to feasibility together with the `IsGreatest` condition
for the attained objective value `c ⬝ᵥ x`. -/
theorem isOptimalSolution_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    isOptimalSolution A b c x ↔
      x ∈ linear_programming_feasible_set A b ∧
        IsGreatest (objectiveValues A b c) (c ⬝ᵥ x) :=
  Iff.rfl

/-- An optimal solution is, in particular, feasible. -/
theorem isOptimalSolution.feasible
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {c : Fin n → ℝ}
    {x : Fin n → ℝ}
    (hx : isOptimalSolution A b c x) :
    x ∈ linear_programming_feasible_set A b :=
  hx.1

/-- An optimal solution attains a greatest element of the objective-value set. -/
theorem isOptimalSolution.isGreatest
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {c : Fin n → ℝ}
    {x : Fin n → ℝ}
    (hx : isOptimalSolution A b c x) :
    IsGreatest (objectiveValues A b c) (c ⬝ᵥ x) :=
  hx.2

/-- The objective value of an optimal solution lies in the attained objective-value set. -/
theorem isOptimalSolution.objective_mem
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {c : Fin n → ℝ}
    {x : Fin n → ℝ}
    (hx : isOptimalSolution A b c x) :
    c ⬝ᵥ x ∈ objectiveValues A b c :=
  hx.2.1

end LinearProgramming

section LinearExtendedSystem

variable {ι κ ρ σ : Type*}
variable [Fintype ι] [Fintype κ]

/-- The lifted feasible set of a real linear system with equality rows
`Aeq x + Beq z = beq` and inequality rows `Aineq x + Bineq z ≤ bineq`.
The variable index types are finite, while the row index types are arbitrary. -/
@[expose] def linear_extended_system
    (Aeq : Matrix ρ ι ℝ)
    (Beq : Matrix ρ κ ℝ)
    (beq : ρ → ℝ)
    (Aineq : Matrix σ ι ℝ)
    (Bineq : Matrix σ κ ℝ)
    (bineq : σ → ℝ) : Set ((ι → ℝ) × (κ → ℝ)) :=
  {xz |
    Aeq.mulVec xz.1 + Beq.mulVec xz.2 = beq ∧
      Aineq.mulVec xz.1 + Bineq.mulVec xz.2 ≤ bineq}

/-- Membership in `linear_extended_system Aeq Beq beq Aineq Bineq bineq` unfolds to the defining
equality and inequality blocks. -/
theorem mem_linear_extended_system_iff
    {Aeq : Matrix ρ ι ℝ}
    {Beq : Matrix ρ κ ℝ}
    {beq : ρ → ℝ}
    {Aineq : Matrix σ ι ℝ}
    {Bineq : Matrix σ κ ℝ}
    {bineq : σ → ℝ}
    {xz : (ι → ℝ) × (κ → ℝ)} :
    xz ∈ linear_extended_system Aeq Beq beq Aineq Bineq bineq ↔
      Aeq.mulVec xz.1 + Beq.mulVec xz.2 = beq ∧
        Aineq.mulVec xz.1 + Bineq.mulVec xz.2 ≤ bineq :=
  Iff.rfl

end LinearExtendedSystem

section Ring

variable {R : Type*} [Ring R]

/-- The slack matrix of a finite ring-valued system at a listed family of points has
entry `b i - (A *ᵥ vertices j) i`. The points need not be feasible or vertices. -/
@[expose] def slack_matrix
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R)
    (b : Fin m → R)
    (vertices : Fin p → Fin n → R) :
    Matrix (Fin m) (Fin p) R :=
  fun i j ↦ b i - (A *ᵥ vertices j) i

/-- The entry of the slack matrix at row `i` and point `j` is the corresponding
slack `b i - (A *ᵥ vertices j) i`. -/
@[simp] theorem slack_matrix_apply
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R)
    (b : Fin m → R)
    (vertices : Fin p → Fin n → R)
    (i : Fin m)
    (j : Fin p) :
    slack_matrix A b vertices i j = b i - (A *ᵥ vertices j) i :=
  rfl

end Ring

namespace slack_matrix

variable {R : Type*} [CommRing R]

/-- The homogenized coefficient matrix has entries `b i` in the unit column and
`-A i k` in coordinate column `k`. -/
@[expose] def leftFactor
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R)
    (b : Fin m → R) :
    Matrix (Fin m) (Unit ⊕ Fin n) R :=
  fun i s ↦ Sum.elim (fun _ ↦ b i) (fun k ↦ -A i k) s

/-- The homogenized point matrix has a unit row of ones and entry `vertices j k`
in coordinate row `k` of point column `j`. -/
@[expose] def rightFactor
    {n v : ℕ}
    (vertices : Fin v → Fin n → R) :
    Matrix (Unit ⊕ Fin n) (Fin v) R :=
  fun s j ↦ Sum.elim (fun _ ↦ (1 : R)) (fun k ↦ vertices j k) s

/-- Homogenizing the affine slack functions factors the slack matrix through the coordinate space
indexed by `Unit ⊕ Fin n`. -/
theorem eq_homogenized_product
    {m n v : ℕ}
    (A : Matrix (Fin m) (Fin n) R)
    (b : Fin m → R)
    (vertices : Fin v → Fin n → R) :
    slack_matrix A b vertices = leftFactor A b * rightFactor vertices := by
  ext i j
  rw [slack_matrix_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp [leftFactor, rightFactor, Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- The slack matrix of an `n`-dimensional affine inequality system at any listed points over a
commutative ring has rank at most `n + 1`. Over `ℝ`, this gives the usual rank bound for polytope
slack matrices. -/
theorem rank_le_ambient_add_one
    {m n v : ℕ}
    (A : Matrix (Fin m) (Fin n) R)
    (b : Fin m → R)
    (vertices : Fin v → Fin n → R) :
    (slack_matrix A b vertices).rank ≤ n + 1 := by
  nontriviality R using Matrix.rank_subsingleton, Nat.succ_le_succ (Nat.zero_le n)
  rw [eq_homogenized_product]
  calc
    (leftFactor A b * rightFactor vertices).rank ≤ (leftFactor A b).rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Unit ⊕ Fin n) := Matrix.rank_le_card_width _
    _ = n + 1 := by simp [Nat.add_comm]

end slack_matrix

section OrderedRing

variable {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]

/-- Over an ordered ring, if every listed point satisfies `A x ≤ b`, then every entry of
the slack matrix is nonnegative. -/
theorem slack_matrix_nonneg
    {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) R}
    {b : Fin m → R}
    {vertices : Fin p → Fin n → R}
    (hvertices : ∀ j, A *ᵥ vertices j ≤ b) :
    ∀ i j, 0 ≤ slack_matrix A b vertices i j := by
  intro i j
  dsimp [slack_matrix]
  exact sub_nonneg.mpr (hvertices j i)

end OrderedRing
