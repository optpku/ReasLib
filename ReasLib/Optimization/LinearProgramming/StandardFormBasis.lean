/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Hom.PowersetCard
public import ReasLib.Optimization.LinearProgramming.StandardForm

/-!
# Bases for standard-form linear programs

A basis selects an invertible square submatrix of the constraint matrix by
choosing and ordering its columns. The associated basic solution solves the
equality constraints on those columns and vanishes elsewhere, so its support
columns are linearly independent. The module also defines the basis dual
vector and reduced costs, and expresses basis optimality as simultaneous
primal and dual feasibility.
-/

public section

open scoped BigOperators Matrix

namespace LinearProgramming

variable {m n : ℕ}
variable {𝕜 : Type*}

open Set.powersetCard

/-- A basis for `A` is a choice of `m` columns whose square
submatrix is nonsingular. The primitive data is the underlying `m`-element column set; the
ordered embedding used to form `A_B` is the canonical increasing enumeration of that set. -/
structure StandardFormBasis
    [Semiring 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) where
  /-- The chosen set of columns. -/
  columns : Set.powersetCard (Fin n) m
  /-- The square submatrix on the chosen columns is a unit. -/
  basisMatrix_isUnit :
    IsUnit (A.submatrix id (ofFinEmbEquiv.symm columns))

namespace StandardFormBasis

section Semiring

variable [Semiring 𝕜]
variable {A : Matrix (Fin m) (Fin n) 𝕜}

/-- The canonical increasing enumeration of the basis columns. -/
abbrev cols (B : StandardFormBasis A) : Fin m ↪o Fin n :=
  ofFinEmbEquiv.symm B.columns

/-- Construct a basis from an increasing enumeration of columns whose square submatrix is a unit. -/
def ofCols (e : Fin m ↪o Fin n) (h : IsUnit (A.submatrix id e)) : StandardFormBasis A := by
  refine ⟨ofFinEmbEquiv e, ?_⟩
  simpa only [Equiv.symm_apply_apply] using h

/-- The canonical column enumeration of a basis constructed by `ofCols` is the given embedding. -/
theorem cols_ofCols (e : Fin m ↪o Fin n) (h : IsUnit (A.submatrix id e)) :
    (ofCols e h).cols = e := by
  change ofFinEmbEquiv.symm (ofFinEmbEquiv e) = e
  exact ofFinEmbEquiv.symm_apply_apply e

/-- The square matrix `A_B` extracted from the basis columns. -/
abbrev basisMatrix (B : StandardFormBasis A) : Matrix (Fin m) (Fin m) 𝕜 :=
  A.submatrix id B.cols

/-- The canonical ordered embedding enumerates exactly the chosen basis columns. -/
theorem mem_columns_iff_mem_range
    (B : StandardFormBasis A)
    (j : Fin n) :
    j ∈ B.columns ↔ j ∈ Set.range B.cols := by
  simpa [cols] using
    (mem_range_ofFinEmbEquiv_symm_iff_mem B.columns j).symm

/-- The entries of the basis matrix are the entries of `A` on the chosen columns. -/
theorem basisMatrix_apply
    (B : StandardFormBasis A)
    (i j : Fin m) :
    B.basisMatrix i j = A i (B.cols j) := rfl

/-- The canonical basis-column enumeration identifies
`Fin m` with the range of `B.cols`. -/
noncomputable abbrev colsRangeEquiv
    (B : StandardFormBasis A) :
    Fin m ≃ Set.range B.cols :=
  Equiv.ofInjective B.cols B.cols.injective

/-- The restricted cost vector `c_B` obtained by reading `c` on the basis columns. -/
abbrev basisCosts
    (B : StandardFormBasis A)
    (c : Fin n → 𝕜) : Fin m → 𝕜 :=
  fun i ↦ c (B.cols i)

/-- The entries of `c_B` are the coordinates of `c` on the basis columns. -/
theorem basisCosts_apply
    (B : StandardFormBasis A)
    (c : Fin n → 𝕜)
    (i : Fin m) :
    B.basisCosts c i = c (B.cols i) := rfl

end Semiring

section Field

variable [Field 𝕜]
variable {A : Matrix (Fin m) (Fin n) 𝕜}

/-- The basic variables attached to a basis satisfy
`x_B = A_B⁻¹ b`. -/
noncomputable abbrev basicVariables
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜) : Fin m → 𝕜 :=
  B.basisMatrix⁻¹ *ᵥ b

/-- `x_B` is the vector `(A_B)⁻¹ b`. -/
theorem basicVariables_eq_inv_mulVec
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜) :
    B.basicVariables b = B.basisMatrix⁻¹ *ᵥ b := rfl

/-- The basic solution attached to `B` is the full `n`-vector whose nonzero coordinates occur on
the basis columns and whose basis coordinates are `x_B = A_B⁻¹ b`. -/
@[expose] noncomputable def basicSolution
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜) : Fin n → 𝕜 :=
  Function.extend B.cols (B.basicVariables b) 0

/-- On the basis columns, the full basic solution agrees with `x_B`. -/
theorem basicSolution_apply_cols
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜)
    (i : Fin m) :
    B.basicSolution b (B.cols i) = B.basicVariables b i := by
  have hcols : Function.Injective B.cols := B.cols.injective
  simpa [basicSolution] using hcols.extend_apply (B.basicVariables b) (0 : Fin n → 𝕜) i

/-- Away from the chosen basis columns, the full basic solution vanishes. -/
theorem basicSolution_eq_zero_of_not_mem_columns
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜)
    {j : Fin n}
    (hj : j ∉ B.columns) :
    B.basicSolution b j = 0 := by
  have hrange : j ∉ Set.range B.cols := by
    simpa [B.mem_columns_iff_mem_range j] using hj
  have hcols : ¬ ∃ i, B.cols i = j := by
    simpa [Set.mem_range] using hrange
  rw [basicSolution]
  simpa using Function.extend_apply' (B.basicVariables b) (0 : Fin n → 𝕜) j hcols

/-- Multiplying `A` by the full basic solution is the same as
multiplying the square basis matrix `B.basisMatrix` by the basic-variable vector `B.basicVariables b`. -/
theorem basicSolution_mulVec_eq_basisMatrix_mulVec
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜) :
    A *ᵥ B.basicSolution b = B.basisMatrix *ᵥ B.basicVariables b := by
  -- Restrict the row sum to the basis-column range, then reindex it by
  -- the canonical enumeration `B.cols`.
  ext i
  calc
    (A *ᵥ B.basicSolution b) i = dotProduct (fun j : Fin n ↦ A i j) (B.basicSolution b) := by
      change dotProduct (fun j : Fin n ↦ A i j) (B.basicSolution b) =
        dotProduct (fun j : Fin n ↦ A i j) (B.basicSolution b)
      rfl
    _ = ∑ j : Fin n, A i j * B.basicSolution b j := by
          simp [dotProduct]
    _ =
        Finset.sum (Finset.univ.filter (fun j : Fin n ↦ j ∈ Set.range B.cols))
          (fun j : Fin n ↦ A i j * B.basicSolution b j) := by
            -- Coordinates outside the basis range vanish in the extended basic solution.
            refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
            intro j _ hj_not_mem
            have hj_not_range : j ∉ Set.range B.cols := by
              simpa using hj_not_mem
            have hj_not_columns : j ∉ B.columns := by
              simpa [B.mem_columns_iff_mem_range j] using hj_not_range
            rw [B.basicSolution_eq_zero_of_not_mem_columns b hj_not_columns, mul_zero]
    _ = ∑ j : Set.range B.cols, A i j.1 * B.basicSolution b j.1 := by
          simpa using
            (Finset.sum_subtype_eq_sum_filter
              (s := Finset.univ)
              (p := fun j : Fin n ↦ j ∈ Set.range B.cols)
              (f := fun j : Fin n ↦ A i j * B.basicSolution b j)).symm
    _ = ∑ k : Fin m, A i (B.cols k) * B.basicSolution b (B.cols k) := by
          -- Reindex the surviving sum by the canonical equivalence `Fin m ≃ Set.range B.cols`.
          exact
            (Fintype.sum_equiv B.colsRangeEquiv
              (fun k : Fin m ↦ A i (B.cols k) * B.basicSolution b (B.cols k))
              (fun j : Set.range B.cols ↦ A i j.1 * B.basicSolution b j.1)
              (fun k ↦ rfl)).symm
    _ = ∑ k : Fin m, B.basisMatrix i k * B.basicVariables b k := by
          -- On basis columns, `basicSolution` agrees with `x_B`, and `B.basisMatrix` records those columns.
          simp [B.basicSolution_apply_cols]
    _ = dotProduct (fun k : Fin m ↦ B.basisMatrix i k) (B.basicVariables b) := by
          simp [dotProduct]
    _ = (B.basisMatrix *ᵥ B.basicVariables b) i := by
          change dotProduct (fun k : Fin m ↦ B.basisMatrix i k) (B.basicVariables b) =
            dotProduct (fun k : Fin m ↦ B.basisMatrix i k) (B.basicVariables b)
          rfl

/-- Every nonzero coordinate of the basic solution lies on a
chosen basis column. -/
theorem basicSolution_support_subset_columns
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜) :
    Function.support (B.basicSolution b) ⊆ B.columns := by
  -- A coordinate outside `B.columns` vanishes by construction of the extended basic solution.
  refine Function.support_subset_iff'.2 ?_
  intro j hj
  exact B.basicSolution_eq_zero_of_not_mem_columns b hj

/-- Every support index of the basic solution comes from the
canonical basis-column enumeration `B.cols`. -/
theorem basicSolution_support_mem_range_cols
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜)
    (j : Function.support (B.basicSolution b)) :
    j.1 ∈ Set.range B.cols := by
  -- Convert support membership into basis-column membership, then into range membership.
  rw [← B.mem_columns_iff_mem_range j.1]
  exact B.basicSolution_support_subset_columns b j.2

/-- The basis-attached basic solution solves `A x = b`. -/
theorem basicSolution_eq_system
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜) :
    A *ᵥ B.basicSolution b = b := by
  -- Cancel the basis matrix using the nonsingular inverse and its unit determinant.
  let AB : Matrix (Fin m) (Fin m) 𝕜 := A.submatrix id B.cols
  have hBasisUnit : IsUnit AB := by
    simpa [AB, StandardFormBasis.basisMatrix] using B.basisMatrix_isUnit
  have hdet : IsUnit AB.det :=
    (Matrix.isUnit_iff_isUnit_det (A := AB)).mp hBasisUnit
  have hmul : AB * AB⁻¹ = 1 := Matrix.mul_nonsing_inv (A := AB) hdet
  calc
    A *ᵥ B.basicSolution b = AB *ᵥ B.basicVariables b := by
      simpa [AB, StandardFormBasis.basisMatrix] using
        B.basicSolution_mulVec_eq_basisMatrix_mulVec b
    _ = AB *ᵥ (AB⁻¹ *ᵥ b) := by
          rw [B.basicVariables_eq_inv_mulVec]
    _ = (AB * AB⁻¹) *ᵥ b := by
          exact Matrix.mulVec_mulVec b AB AB⁻¹
    _ = (1 : Matrix (Fin m) (Fin m) 𝕜) *ᵥ b := by
          rw [hmul]
    _ = b := by
          exact Matrix.one_mulVec b

/-- A basis is primal feasible when `(A_B)⁻¹ b` is
coordinatewise nonnegative. -/
abbrev IsPrimalFeasible
    [Preorder 𝕜]
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜) : Prop :=
  0 ≤ B.basicVariables b

/-- Unfolding primal feasibility gives the nonnegativity of `(A_B)⁻¹ b`. -/
theorem isPrimalFeasible_iff
    [Preorder 𝕜]
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜) :
    B.IsPrimalFeasible b ↔ 0 ≤ B.basicVariables b := Iff.rfl

/-- The dual vector associated with a basis is
`ȳ = c_B (A_B)⁻¹`. -/
noncomputable abbrev dualVector
    (B : StandardFormBasis A)
    (c : Fin n → 𝕜) : Fin m → 𝕜 :=
  B.basisCosts c ᵥ* B.basisMatrix⁻¹

/-- `ȳ_B` is the row-vector product `c_B (A_B)⁻¹`. -/
theorem dualVector_eq_vecMul_inv
    (B : StandardFormBasis A)
    (c : Fin n → 𝕜) :
    B.dualVector c = B.basisCosts c ᵥ* B.basisMatrix⁻¹ := rfl

/-- A basis is dual feasible when its associated dual vector is
feasible for the dual system `y A ≥ c`. -/
abbrev IsDualFeasible
    [Preorder 𝕜]
    (B : StandardFormBasis A)
    (c : Fin n → 𝕜) : Prop :=
  B.dualVector c ᵥ* A ≥ c

/-- Unfolding dual feasibility gives the pointwise inequality `ȳ A ≥ c`. -/
theorem isDualFeasible_iff
    [Preorder 𝕜]
    (B : StandardFormBasis A)
    (c : Fin n → 𝕜) :
    B.IsDualFeasible c ↔ B.dualVector c ᵥ* A ≥ c := Iff.rfl

/-- The reduced costs associated with a basis are the coefficients
of `c - ȳ A`. -/
noncomputable abbrev reducedCosts
    (B : StandardFormBasis A)
    (c : Fin n → 𝕜) : Fin n → 𝕜 :=
  c - B.dualVector c ᵥ* A

/-- The reduced costs are exactly the coefficients of `c - ȳ A`. -/
theorem reducedCosts_eq
    (B : StandardFormBasis A)
    (c : Fin n → 𝕜) :
    B.reducedCosts c = c - B.dualVector c ᵥ* A := rfl

/-- A basis is optimal when it is both primal feasible and dual
feasible. -/
@[expose] def IsOptimal
    [Preorder 𝕜]
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜)
    (c : Fin n → 𝕜) : Prop :=
  B.IsPrimalFeasible b ∧ B.IsDualFeasible c

/-- Unfolding optimality gives the conjunction of primal and dual feasibility. -/
theorem isOptimal_iff
    [Preorder 𝕜]
    (B : StandardFormBasis A)
    (b : Fin m → 𝕜)
    (c : Fin n → 𝕜) :
    B.IsOptimal b c ↔ B.IsPrimalFeasible b ∧ B.IsDualFeasible c := Iff.rfl

/-- An optimal basis is primal feasible. -/
theorem IsOptimal.primalFeasible
    [Preorder 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : StandardFormBasis A}
    {b : Fin m → 𝕜}
    {c : Fin n → 𝕜}
    (h : B.IsOptimal b c) :
    B.IsPrimalFeasible b :=
  h.1

/-- An optimal basis is dual feasible. -/
theorem IsOptimal.dualFeasible
    [Preorder 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {B : StandardFormBasis A}
    {b : Fin m → 𝕜}
    {c : Fin n → 𝕜}
    (h : B.IsOptimal b c) :
    B.IsDualFeasible c :=
  h.2

end Field

end StandardFormBasis

/-- A solution of `A x = b` is basic when it is the basic solution
attached to some `m`-column invertible basis of `A`. -/
@[expose] def IsBasicSolution
    [Field 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜)
    (b : Fin m → 𝕜)
    (x : Fin n → 𝕜) : Prop :=
  ∃ B : StandardFormBasis A, B.basicSolution b = x

/-- Unfolding `IsBasicSolution A b x` gives existence of a basis whose associated basic
solution is `x`. -/
theorem isBasicSolution_iff
    [Field 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {b : Fin m → 𝕜}
    {x : Fin n → 𝕜} :
    IsBasicSolution A b x ↔ ∃ B : StandardFormBasis A, B.basicSolution b = x := Iff.rfl

/-- A basic solution satisfies the equality constraints. -/
theorem IsBasicSolution.eq_system
    [Field 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {b : Fin m → 𝕜}
    {x : Fin n → 𝕜}
    (h : IsBasicSolution A b x) :
    A *ᵥ x = b := by
  rcases h with ⟨B, rfl⟩
  exact B.basicSolution_eq_system b

/-- A basic solution has linearly independent support columns. This
follows from realizing `x` as the basis-attached basic solution for some invertible `m`-column
basis. -/
theorem IsBasicSolution.support_columns_linearIndependent
    [Field 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {b : Fin m → 𝕜}
    {x : Fin n → 𝕜}
    (h : IsBasicSolution A b x) :
    LinearIndependent 𝕜 (fun j : Function.support x ↦ fun i : Fin m ↦ A i j) := by
  rcases h with ⟨B, rfl⟩
  let toBasis : Function.support (B.basicSolution b) → Fin m :=
    fun j ↦ B.colsRangeEquiv.symm ⟨j.1, B.basicSolution_support_mem_range_cols b j⟩
  have htoBasis_apply (j : Function.support (B.basicSolution b)) :
      B.cols (toBasis j) = j.1 := by
    -- Each support index already lies in the range of `B.cols`, so `toBasis` recovers its unique
    -- basis index.
    simpa [toBasis, StandardFormBasis.colsRangeEquiv] using
      (Equiv.apply_ofInjective_symm B.cols.injective
        ⟨j.1, B.basicSolution_support_mem_range_cols b j⟩)
  have htoBasis_injective : Function.Injective toBasis := by
    -- The recovered basis index is unique because `B.cols` is injective.
    intro j₁ j₂ hEq
    apply Subtype.ext
    have hcols : B.cols (toBasis j₁) = B.cols (toBasis j₂) := congrArg B.cols hEq
    simpa [htoBasis_apply j₁, htoBasis_apply j₂] using hcols
  have hBasisColumns :
      LinearIndependent 𝕜 (fun k : Fin m ↦ fun i : Fin m ↦ A i (B.cols k)) := by
    -- The square basis matrix has linearly independent columns, and those columns are exactly the
    -- columns of `A` selected by `B`.
    let AB : Matrix (Fin m) (Fin m) 𝕜 := A.submatrix id B.cols
    have hBasisUnit : IsUnit AB := by
      simpa [AB, StandardFormBasis.basisMatrix] using B.basisMatrix_isUnit
    have hBasisMatrix : LinearIndependent 𝕜 AB.col :=
      (Matrix.linearIndependent_col_iff_isUnit (A := AB)).mpr hBasisUnit
    exact hBasisMatrix
  -- Pull the support-indexed columns back to the basis-column family.
  convert (LinearIndependent.comp hBasisColumns toBasis htoBasis_injective) using 1
  funext j
  ext i
  simp [Function.comp, htoBasis_apply]

/-- A basic feasible solution is a basic solution whose
coordinates are nonnegative. -/
@[expose] def IsBasicFeasibleSolution
    [Field 𝕜] [Preorder 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜)
    (b : Fin m → 𝕜)
    (x : Fin n → 𝕜) : Prop :=
  0 ≤ x ∧ IsBasicSolution A b x

/-- Unfolding `IsBasicFeasibleSolution A b x` gives nonnegativity together with basicity. -/
theorem isBasicFeasibleSolution_iff
    [Field 𝕜] [Preorder 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {b : Fin m → 𝕜}
    {x : Fin n → 𝕜} :
    IsBasicFeasibleSolution A b x ↔ 0 ≤ x ∧ IsBasicSolution A b x := Iff.rfl

/-- A basic feasible solution belongs to the standard equality-form feasible set. -/
theorem IsBasicFeasibleSolution.feasible
    [Field 𝕜] [Preorder 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {b : Fin m → 𝕜}
    {x : Fin n → 𝕜}
    (h : IsBasicFeasibleSolution A b x) :
    x ∈ standardEqualityForm A b := by
  exact ⟨h.2.eq_system, h.1⟩

/-- A basic feasible solution is basic. -/
theorem IsBasicFeasibleSolution.basic
    [Field 𝕜] [Preorder 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜}
    {b : Fin m → 𝕜}
    {x : Fin n → 𝕜}
    (h : IsBasicFeasibleSolution A b x) :
    IsBasicSolution A b x :=
  h.2

end LinearProgramming
