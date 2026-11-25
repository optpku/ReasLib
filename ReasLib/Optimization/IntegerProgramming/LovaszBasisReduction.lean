module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import ReasLib.LinearAlgebra.Matrix.RationalBasis
public import ReasLib.Optimization.IntegerProgramming.BasisReduction

open Module
open ReasLib.Optimization.IntegerProgramming.BasisReduction
open scoped Matrix

@[expose] public section

/-- A Lovász basis reduction algorithm on rational bases of `ℝ^n` produces a run of the basis
reduction procedure on successive bases, together with an explicit termination index and a
polynomial bit-operation bound in the encoding size of the original basis. Every basis in the run
generates the same lattice as the original input basis. -/
structure LovaszBasisReductionAlgorithm (n : ℕ) where
  basisAt : RationalBasis n → ℕ → Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
  terminationIndex : RationalBasis n → ℕ
  bitOperationCount : RationalBasis n → ℕ
  starts_from_input :
    ∀ B : RationalBasis n, basisAt B 0 = B.basis
  preserves_lattice :
    ∀ (B : RationalBasis n) (t : ℕ),
      (EuclideanSpace.equiv (Fin n) ℝ).symm ''
          matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (basisAt B t))
  size_reduction :
    ∀ (B : RationalBasis n) (t : ℕ), 0 < t → basis_reduction_condition_i (basisAt B t)
  termination_condition_i :
    ∀ B : RationalBasis n, basis_reduction_condition_i (basisAt B (terminationIndex B))
  termination_condition_ii :
    ∀ B : RationalBasis n, basis_reduction_condition_ii (basisAt B (terminationIndex B))
  polynomial_iteration_bound :
    ∃ p : Polynomial ℕ,
      ∀ B : RationalBasis n,
        terminationIndex B ≤ p.eval B.encodingSize
  polynomial_bit_bound :
    ∃ p : Polynomial ℕ,
      ∀ B : RationalBasis n,
        bitOperationCount B ≤ p.eval B.encodingSize

/-- The output basis at the recorded termination index on input `B`. -/
def LovaszBasisReductionAlgorithm.basisAtTermination
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) (B : RationalBasis n) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  A.basisAt B (A.terminationIndex B)

/-- The basis output by a Lovász basis reduction algorithm at its termination index is reduced. -/
theorem LovaszBasisReductionAlgorithm.reducedBasisAtTermination
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) (B : RationalBasis n) :
    IsReducedBasis (A.basisAt B (A.terminationIndex B)) :=
  isReducedBasis_iff.mpr ⟨A.termination_condition_i B, A.termination_condition_ii B⟩

/-- A Lovász basis reduction algorithm terminates on every rational input basis. -/
theorem LovaszBasisReductionAlgorithm.terminates_on
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) (B : RationalBasis n) :
    ∃ t : ℕ, IsReducedBasis (A.basisAt B t) :=
  ⟨A.terminationIndex B, A.reducedBasisAtTermination B⟩

/-- A Lovász basis reduction algorithm has a polynomial bound on its number of iterations in the
encoding size of the original basis. -/
theorem LovaszBasisReductionAlgorithm.iteration_count_polynomially_bounded
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) :
    ∃ p : Polynomial ℕ,
      ∀ B : RationalBasis n,
        A.terminationIndex B ≤ p.eval B.encodingSize := by
  -- The required polynomial bound is already stored as part of the algorithm data.
  simpa using A.polynomial_iteration_bound

/-- A Lovász basis reduction algorithm has a polynomial bound on its bit-operation count in the
encoding size of the original basis. -/
theorem LovaszBasisReductionAlgorithm.bit_operation_count_polynomially_bounded
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) :
    ∃ p : Polynomial ℕ,
      ∀ B : RationalBasis n,
        A.bitOperationCount B ≤ p.eval B.encodingSize := by
  -- The required bit-complexity bound is already stored as part of the algorithm data.
  simpa using A.polynomial_bit_bound

/-- A certified Lovász basis reduction run has a reduced output on every rational input basis.
Its iteration and bit-operation counts are each bounded by a polynomial in the input encoding size. -/
theorem lovaszBasisReductionAlgorithmSpec
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) :
    (∀ B : RationalBasis n, IsReducedBasis (A.basisAt B (A.terminationIndex B))) ∧
      (∃ p : Polynomial ℕ,
        ∀ B : RationalBasis n, A.terminationIndex B ≤ p.eval B.encodingSize) ∧
      ∃ p : Polynomial ℕ,
        ∀ B : RationalBasis n, A.bitOperationCount B ≤ p.eval B.encodingSize := by
  -- Unpack the termination certificate and both polynomial bounds already stored in `A`.
  refine ⟨?_, ?_⟩
  · intro B
    exact A.reducedBasisAtTermination B
  · refine ⟨A.polynomial_iteration_bound, A.polynomial_bit_bound⟩
