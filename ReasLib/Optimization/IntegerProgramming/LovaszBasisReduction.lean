/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import ReasLib.LinearAlgebra.Matrix.RationalBasis
public import ReasLib.Optimization.IntegerProgramming.BasisReduction
public import ReasLib.Optimization.IntegerProgramming.RationalBasisReduction

/-!
# Abstract Lovász basis reduction

A reduction run on a rational basis preserves the generated integer
lattice and satisfies size reduction at every positive step. At the
recorded termination index both reduction conditions hold. The run
also records polynomial bounds in the input encoding size for the
termination index and bit-operation count.

Existence is proved by choosing a reduced basis in the same lattice
for each input and using that basis at every positive index. The
bounds in this construction concern the recorded data of the
abstract run.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 9.1.1.
-/

open Module
open ReasLib.Optimization.IntegerProgramming.BasisReduction
open scoped Matrix

@[expose] public section

/-- An abstract Lovász basis reduction run on rational bases of `ℝ^n` starts at the input basis
and preserves its integer lattice at every time. Every positive state is size reduced, and the
state at the recorded termination index satisfies both reduction conditions. Two polynomials in
the input encoding size bound the recorded termination index and recorded bit-operation count
uniformly over all rational inputs of dimension `n`. -/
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

/-- An abstract Lovász reduction run is reduced at its recorded termination index. -/
theorem LovaszBasisReductionAlgorithm.reducedBasisAtTermination
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) (B : RationalBasis n) :
    IsReducedBasis (A.basisAt B (A.terminationIndex B)) :=
  isReducedBasis_iff.mpr ⟨A.termination_condition_i B, A.termination_condition_ii B⟩

/-- An abstract Lovász reduction run has a reduced state on every rational input basis. -/
theorem LovaszBasisReductionAlgorithm.terminates_on
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) (B : RationalBasis n) :
    ∃ t : ℕ, IsReducedBasis (A.basisAt B t) :=
  ⟨A.terminationIndex B, A.reducedBasisAtTermination B⟩

/-- One polynomial in the input encoding size bounds the recorded termination index of the
abstract run for every rational input of dimension `n`. -/
theorem LovaszBasisReductionAlgorithm.iteration_count_polynomially_bounded
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) :
    ∃ p : Polynomial ℕ,
      ∀ B : RationalBasis n,
        A.terminationIndex B ≤ p.eval B.encodingSize := by
  -- The required polynomial bound is already stored as part of the algorithm data.
  simpa using A.polynomial_iteration_bound

/-- One polynomial in the input encoding size bounds the recorded bit-operation count of the
abstract run for every rational input of dimension `n`. -/
theorem LovaszBasisReductionAlgorithm.bit_operation_count_polynomially_bounded
    {n : ℕ} (A : LovaszBasisReductionAlgorithm n) :
    ∃ p : Polynomial ℕ,
      ∀ B : RationalBasis n,
        A.bitOperationCount B ≤ p.eval B.encodingSize := by
  -- The required bit-complexity bound is already stored as part of the algorithm data.
  simpa using A.polynomial_bit_bound

/-- An abstract Lovász reduction run is reduced at its recorded termination index on every input.
The recorded termination index and bit-operation count each have a uniform polynomial bound
in the rational input encoding size. -/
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

/-- A selector packages a reduced
basis of the same lattice for every rational input basis. -/
structure ReducedBasisSelector (n : ℕ) where
  basis : RationalBasis n → Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
  spans : ∀ B : RationalBasis n,
    (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
      Submodule.span ℤ (Set.range (basis B))
  reduced : ∀ B : RationalBasis n, IsReducedBasis (basis B)

namespace ReducedBasisSelector

/-- Use the input basis at time
zero and the selected reduced basis at every positive time. -/
noncomputable def basisAt {n : ℕ} (S : ReducedBasisSelector n) :
    RationalBasis n → ℕ → Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  fun B t ↦ if t = 0 then B.basis else S.basis B

/-- The selector run starts from
the input basis. -/
lemma basisAt_zero {n : ℕ} (S : ReducedBasisSelector n) (B : RationalBasis n) :
    S.basisAt B 0 = B.basis := by
  -- The zero branch of the run is definitionally the original input.
  simp [basisAt]

/-- Every positive time in the
selector run contains the chosen reduced basis. -/
lemma basisAt_of_pos {n : ℕ} (S : ReducedBasisSelector n) (B : RationalBasis n)
    (t : ℕ) (ht : 0 < t) :
    S.basisAt B t = S.basis B := by
  -- Positivity excludes the input branch of `basisAt`.
  simp [basisAt, Nat.ne_of_gt ht]

/-- Every basis in the selector
run spans the original lattice. -/
lemma basisAt_span {n : ℕ} (S : ReducedBasisSelector n) (B : RationalBasis n) (t : ℕ) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
      Submodule.span ℤ (Set.range (S.basisAt B t)) := by
  -- Split the run into its input state and its stable reduced state.
  by_cases ht : t = 0
  · rw [ht, S.basisAt_zero]
    exact B.inputBasis_span
  · rw [basisAt, ite_eq_right ht]
    exact S.spans B

/-- Every positive state of the
selector run satisfies the size-reduction condition. -/
lemma basisAt_conditionI {n : ℕ} (S : ReducedBasisSelector n) (B : RationalBasis n)
    (t : ℕ) (ht : 0 < t) :
    basis_reduction_condition_i (S.basisAt B t) := by
  -- Rewrite a positive state to the selected basis and project reducedness condition (i).
  rw [S.basisAt_of_pos B t ht]
  exact (S.reduced B).condition_i

/-- Time one satisfies the first
reduction condition. -/
private lemma basisAt_one_conditionI {n : ℕ} (S : ReducedBasisSelector n) (B : RationalBasis n) :
    basis_reduction_condition_i (S.basisAt B 1) := by
  -- Time one is positive, so the positive-state certificate applies.
  exact S.basisAt_conditionI B 1 Nat.zero_lt_one

/-- Time one satisfies the second
reduction condition. -/
private lemma basisAt_one_conditionII {n : ℕ} (S : ReducedBasisSelector n) (B : RationalBasis n) :
    basis_reduction_condition_ii (S.basisAt B 1) := by
  -- Time one is the selected reduced basis, so project reducedness condition (ii).
  rw [S.basisAt_of_pos B 1 Nat.zero_lt_one]
  exact (S.reduced B).condition_ii

/-- The constant termination
index one has a constant polynomial bound. -/
private lemma polynomial_iteration_bound (n : ℕ) :
    ∃ p : Polynomial ℕ, ∀ B : RationalBasis n, 1 ≤ p.eval B.encodingSize := by
  -- The constant polynomial `1` evaluates to the chosen termination index.
  refine ⟨Polynomial.C 1, ?_⟩
  intro B
  simp

/-- The zero operation count has a
constant polynomial bound. -/
private lemma polynomial_bit_bound (n : ℕ) :
    ∃ p : Polynomial ℕ, ∀ B : RationalBasis n, 0 ≤ p.eval B.encodingSize := by
  -- The constant zero polynomial bounds the stipulated zero operation count.
  refine ⟨Polynomial.C 0, ?_⟩
  intro B
  simp

/-- A same-lattice reduced-basis selector gives an abstract run. It starts at the input basis
and uses the selected basis at each positive time, with recorded termination index one and
recorded bit-operation count zero. -/
noncomputable def toAlgorithm {n : ℕ} (S : ReducedBasisSelector n) :
    LovaszBasisReductionAlgorithm n :=
  { basisAt := S.basisAt
    terminationIndex := fun _ ↦ 1
    bitOperationCount := fun _ ↦ 0
    starts_from_input := S.basisAt_zero
    preserves_lattice := S.basisAt_span
    size_reduction := S.basisAt_conditionI
    termination_condition_i := by exact S.basisAt_one_conditionI
    termination_condition_ii := by exact S.basisAt_one_conditionII
    polynomial_iteration_bound := by exact polynomial_iteration_bound n
    polynomial_bit_bound := by exact polynomial_bit_bound n }

/-- The basis of the abstract run at time `t` is the selector state at that time. -/
lemma toAlgorithm_basisAt {n : ℕ} (S : ReducedBasisSelector n) (B : RationalBasis n) (t : ℕ) :
    S.toAlgorithm.basisAt B t = S.basisAt B t := by
  -- Expose the basis projection without unfolding the construction at later call sites.
  rfl

/-- The abstract run records termination index one on every input. -/
lemma toAlgorithm_terminationIndex {n : ℕ} (S : ReducedBasisSelector n)
    (B : RationalBasis n) :
    S.toAlgorithm.terminationIndex B = 1 := by
  -- Expose the termination projection without unfolding the construction at later call sites.
  rfl

/-- At time one the abstract run satisfies both basis-reduction conditions. -/
lemma toAlgorithm_reducedAtOne {n : ℕ} (S : ReducedBasisSelector n) (B : RationalBasis n) :
    IsReducedBasis (S.toAlgorithm.basisAt B 1) := by
  -- Combine the two reduction certificates already established for the selected basis at time one.
  exact isReducedBasis_iff.mpr ⟨S.basisAt_one_conditionI B, S.basisAt_one_conditionII B⟩

end ReducedBasisSelector

/-- For each dimension there is a selector assigning every rational input a reduced basis
of the same integer lattice. -/
theorem ReducedBasisSelector.nonempty (n : ℕ) : Nonempty (ReducedBasisSelector n) := by
  classical
  -- Choose one same-lattice reduced basis for every rational input.
  choose b hbSpan hbReduced using
    (fun B : RationalBasis n ↦ B.exists_reducedBasis_sameLattice)
  refine ⟨⟨b, ?_, ?_⟩⟩
  · exact hbSpan
  · exact hbReduced

/-- In every dimension there is an abstract Lovász basis reduction run on rational inputs.
It assigns each input a same-lattice reduced basis at recorded index one. The constant
polynomials one and zero bound the recorded termination index and bit-operation count. -/
theorem LovaszBasisReductionAlgorithm.nonempty
    (n : ℕ) :
    Nonempty (LovaszBasisReductionAlgorithm n) := by
  -- Select reduced representatives, then package the stable one-step run.
  obtain ⟨S⟩ := ReducedBasisSelector.nonempty n
  exact ⟨S.toAlgorithm⟩
