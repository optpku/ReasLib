/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.InformationTheory.EncodingSize
public import ReasLib.Optimization.Problems.Computational
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Binary integer linear feasibility

An instance consists of an integer matrix `A` and a right-hand side `b`.
Feasibility asks for a vector in `{0, 1}ⁿ` satisfying `A x ≤ b`. The module
relates Boolean assignments to integer feasible vectors and packages the
feasibility predicate as a decision problem whose encoding size is the sum
of the encoded row sizes and right-hand-side size.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.3.3.
-/

@[expose] public section

open scoped BigOperators Matrix

/-- A binary integer linear feasibility instance consists of an integer matrix together with an
integer right-hand side vector. -/
structure ZeroOneILPInstance where
  m : ℕ
  n : ℕ
  matrix : Matrix (Fin m) (Fin n) ℤ
  rhs : Fin m → ℤ

namespace ZeroOneILPInstance

/-- Build a binary integer linear feasibility instance from its coefficient matrix and right-hand
side vector. -/
def ofSystem {m n : ℕ} (matrix : Matrix (Fin m) (Fin n) ℤ) (rhs : Fin m → ℤ) :
    ZeroOneILPInstance where
  m := m
  n := n
  matrix := matrix
  rhs := rhs

/-- The coefficient matrix of `ZeroOneILPInstance.ofSystem matrix rhs` is `matrix`. -/
theorem ofSystem_matrix {m n : ℕ} (matrix : Matrix (Fin m) (Fin n) ℤ) (rhs : Fin m → ℤ) :
    (ZeroOneILPInstance.ofSystem matrix rhs).matrix = matrix := rfl

/-- The right-hand side vector of `ZeroOneILPInstance.ofSystem matrix rhs` is `rhs`. -/
theorem ofSystem_rhs {m n : ℕ} (matrix : Matrix (Fin m) (Fin n) ℤ) (rhs : Fin m → ℤ) :
    (ZeroOneILPInstance.ofSystem matrix rhs).rhs = rhs := rfl

/-- The encoding size of a binary integer linear feasibility instance is the sum of the encoding
sizes of its matrix rows and its right-hand side vector. -/
def encodingSize (I : ZeroOneILPInstance) : ℕ :=
  (∑ i, EncodingSize.integerVector (I.matrix i)) + EncodingSize.integerVector I.rhs

/-- Expanding `I.encodingSize` gives the rowwise matrix contribution plus the right-hand side
contribution. -/
theorem encodingSize_eq (I : ZeroOneILPInstance) :
    I.encodingSize =
      (∑ i, EncodingSize.integerVector (I.matrix i)) + EncodingSize.integerVector I.rhs := rfl

/-- A binary integer linear feasibility instance is feasible when some binary vector satisfies the
system `I.matrix *ᵥ x ≤ I.rhs`. -/
def hasFeasibleAssignment (I : ZeroOneILPInstance) : Prop :=
  ∃ β : Fin I.n → Bool, ∀ i, (I.matrix *ᵥ (fun j ↦ if β j then 1 else 0)) i ≤ I.rhs i

/-- The feasible set of a binary integer linear system consists of its binary integer vectors
satisfying `I.matrix *ᵥ x ≤ I.rhs`. -/
def feasibleSet (I : ZeroOneILPInstance) : Set (Fin I.n → ℤ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ I.matrix *ᵥ x ≤ I.rhs}

/-- Membership in `I.feasibleSet` is exactly the source binary-system feasibility condition. -/
theorem mem_feasibleSet_iff (I : ZeroOneILPInstance) (x : Fin I.n → ℤ) :
    x ∈ I.feasibleSet ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ I.matrix *ᵥ x ≤ I.rhs := Iff.rfl

/-- An integer vector is binary exactly when it is the coordinatewise 0/1 encoding of a
Boolean vector. -/
theorem binary_iff_exists_boolVector
    {n : ℕ} (x : Fin n → ℤ) :
    (∀ j, x j = 0 ∨ x j = 1) ↔
      ∃ τ : Fin n → Bool, (fun j ↦ if τ j then (1 : ℤ) else 0) = x := by
  constructor
  · intro hbinary
    let τ : Fin n → Bool := fun j ↦ if x j = 1 then true else false
    refine ⟨τ, ?_⟩
    -- Decode each binary coordinate and verify that re-encoding returns it.
    funext j
    dsimp only [τ]
    rcases hbinary j with hzero | hone
    · simp [hzero]
    · simp [hone]
  · rintro ⟨τ, hτ⟩
    intro j
    -- Transport the evident binary alternative along the encoding equality.
    rw [← congrFun hτ j]
    cases τ j <;> simp

/-- Expanding `I.hasFeasibleAssignment` recovers the textbook existential over an integer vector
whose coordinates are all `0` or `1`. -/
theorem hasFeasibleAssignment_iff_exists_binaryIntVector (I : ZeroOneILPInstance) :
    I.hasFeasibleAssignment ↔
      ∃ x : Fin I.n → ℤ, (∀ j, x j = 0 ∨ x j = 1) ∧ I.matrix *ᵥ x ≤ I.rhs := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun j ↦ if β j then 1 else 0, (binary_iff_exists_boolVector _).mpr ⟨β, rfl⟩, ?_⟩
    intro i
    exact hβ i
  · rintro ⟨x, hxBinary, hxFeasible⟩
    obtain ⟨β, hβ⟩ := (binary_iff_exists_boolVector x).mp hxBinary
    refine ⟨β, ?_⟩
    rw [hβ]
    exact hxFeasible

/-- A binary integer linear system is feasible exactly when its canonical feasible set is
nonempty. -/
theorem hasFeasibleAssignment_iff_exists_mem_feasibleSet (I : ZeroOneILPInstance) :
    I.hasFeasibleAssignment ↔ ∃ x : Fin I.n → ℤ, x ∈ I.feasibleSet := by
  simpa [feasibleSet] using I.hasFeasibleAssignment_iff_exists_binaryIntVector

/-- The canonical decision problem attached to binary integer linear feasibility uses instances
`ZeroOneILPInstance`, the encoding size `ZeroOneILPInstance.encodingSize`, and the Boolean answer
obtained from decidable feasibility. -/
noncomputable def decisionProblem : DecisionProblem where
  Instance := ZeroOneILPInstance
  encodingSize := ZeroOneILPInstance.encodingSize
  answer := fun I ↦ by
    classical
    exact decide I.hasFeasibleAssignment

/-- The Boolean answer of `ZeroOneILPInstance.decisionProblem` is true exactly when the underlying
binary integer linear system has a feasible `0/1` solution. -/
theorem decisionProblem_answer_eq_true_iff (I : ZeroOneILPInstance) :
    ZeroOneILPInstance.decisionProblem.answer I = true ↔ I.hasFeasibleAssignment := by
  classical
  simp [decisionProblem]

end ZeroOneILPInstance
