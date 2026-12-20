/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.SAT.ClauseMatrix
public import ReasLib.Optimization.IntegerProgramming.ZeroOneILP

/-!
# Translating SAT to binary integer linear feasibility

Negating the linear clause inequalities puts them in the form
`A x ≤ b` used by the binary integer program. The translation preserves
satisfiability and sends each satisfying Boolean assignment to its
feasible binary vector. A counterexample to an additional clause
corresponds to a feasible vector that violates its clause bound,
equivalently one attaining the lower bound given by the negated
negative-literal count.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 2.5.
-/

public section

namespace SAT.Instance

/-- The SAT-to-`0/1`-ILP translation packages the equivalent `≤` system obtained by negating the
clause inequalities `A x ≥ 1 - n(A)`. -/
@[expose] def toZeroOneILP (I : SAT.Instance) : ZeroOneILPInstance :=
  ZeroOneILPInstance.ofSystem (-I.constraintMatrix) (fun i ↦ - I.rhs i)

/-- A SAT instance has a satisfying Boolean assignment exactly when its translated binary
integer linear system has a feasible assignment. -/
theorem satisfiable_iff_zeroOneILP_feasible (I : SAT.Instance) :
    I.hasSatisfyingAssignment ↔ I.toZeroOneILP.hasFeasibleAssignment := by
  rw [I.hasSatisfyingAssignment_iff]
  unfold ZeroOneILPInstance.hasFeasibleAssignment toZeroOneILP
    ZeroOneILPInstance.ofSystem
  constructor
  · rintro ⟨tau, hsatisfies⟩
    refine ⟨tau, ?_⟩
    intro i
    dsimp only
    -- Translate clause satisfaction to the corresponding unnegated row inequality.
    have hobjective :=
      ((I.clauses i).satisfiedBy_iff_rhs_le_objective tau).mp (hsatisfies i)
    -- Negating both sides puts that inequality in the stored `≤` orientation.
    rw [Matrix.neg_mulVec, Pi.neg_apply,
      constraintMatrix_mulVec_eq_objective I i]
    unfold rhs negativeCount
    omega
  · rintro ⟨tau, hfeasible⟩
    refine ⟨tau, ?_⟩
    intro i
    -- Normalize the feasible translated row back to the clause objective inequality.
    have hrow := hfeasible i
    dsimp only at hrow
    rw [Matrix.neg_mulVec, Pi.neg_apply,
      constraintMatrix_mulVec_eq_objective I i] at hrow
    unfold rhs negativeCount at hrow
    -- The sharp objective characterization recovers satisfaction of this clause.
    apply ((I.clauses i).satisfiedBy_iff_rhs_le_objective tau).mpr
    omega

/-- The 0/1 integer encoding of a Boolean assignment belongs to the feasible set of the
translated system exactly when the assignment satisfies every clause. -/
theorem boolVector_mem_toZeroOneILP_feasibleSet_iff
    (I : SAT.Instance) (τ : Fin I.n → Bool) :
    (fun j ↦ if τ j then (1 : ℤ) else 0) ∈ I.toZeroOneILP.feasibleSet ↔
      ∀ i : Fin I.m, (I.clauses i).satisfiedBy τ := by
  constructor
  · intro hfeasible
    rcases (ZeroOneILPInstance.mem_feasibleSet_iff I.toZeroOneILP _).mp hfeasible with
      ⟨_hbinary, hrows⟩
    intro i
    -- Normalize the stored negated row inequality back to the source clause bound.
    have hrow :
        (-I.constraintMatrix).mulVec (fun j : Fin I.n ↦ if τ j then (1 : ℤ) else 0) i ≤
          -I.rhs i := hrows i
    rw [Matrix.neg_mulVec, Pi.neg_apply] at hrow
    have hmatrix :
        I.constraintMatrix.mulVec (fun j : Fin I.n ↦ if τ j then (1 : ℤ) else 0) i =
          (I.clauses i).objective (fun j ↦ if τ j then (1 : ℤ) else 0) :=
      constraintMatrix_mulVec_eq_objective I i _
    have hunnegated :
        I.rhs i ≤
          I.constraintMatrix.mulVec (fun j : Fin I.n ↦ if τ j then (1 : ℤ) else 0) i :=
      neg_le_neg_iff.mp hrow
    rw [hmatrix] at hunnegated
    unfold rhs negativeCount at hunnegated
    exact ((I.clauses i).satisfiedBy_iff_rhs_le_objective τ).mpr hunnegated
  · intro hsatisfies
    apply (ZeroOneILPInstance.mem_feasibleSet_iff I.toZeroOneILP _).mpr
    refine ⟨?_, ?_⟩
    · exact (ZeroOneILPInstance.binary_iff_exists_boolVector _).mpr ⟨τ, rfl⟩
    · change ∀ i : Fin I.m,
        (-I.constraintMatrix).mulVec (fun j : Fin I.n ↦ if τ j then (1 : ℤ) else 0) i ≤
          -I.rhs i
      intro i
      -- Negate the semantic clause bound to obtain the translated row inequality.
      have hobjective :=
        ((I.clauses i).satisfiedBy_iff_rhs_le_objective τ).mp (hsatisfies i)
      rw [Matrix.neg_mulVec, Pi.neg_apply]
      have hmatrix :
          I.constraintMatrix.mulVec (fun j : Fin I.n ↦ if τ j then (1 : ℤ) else 0) i =
            (I.clauses i).objective (fun j ↦ if τ j then (1 : ℤ) else 0) :=
        constraintMatrix_mulVec_eq_objective I i _
      have hunnegated :
          I.rhs i ≤
            I.constraintMatrix.mulVec (fun j : Fin I.n ↦ if τ j then (1 : ℤ) else 0) i := by
        rw [hmatrix]
        unfold rhs negativeCount
        exact hobjective
      exact neg_le_neg hunnegated

/-- A Boolean assignment satisfying every clause of a SAT instance and falsifying a given
clause exists exactly when a feasible point of the translated 0/1 integer program has
objective for that clause strictly below one minus its negative-literal count. -/
theorem counterexample_iff_exists_feasible_violation
    (I : SAT.Instance) (C : SAT.Clause I.n) :
    (∃ τ : Fin I.n → Bool, (∀ i : Fin I.m, (I.clauses i).satisfiedBy τ) ∧ ¬ C.satisfiedBy τ) ↔
      ∃ x : Fin I.n → ℤ, x ∈ I.toZeroOneILP.feasibleSet ∧
        C.objective x < 1 - (C.negativeCount : ℤ) := by
  constructor
  · rintro ⟨τ, hsatisfies, hnotSatisfied⟩
    let x : Fin I.n → ℤ := fun j ↦ if τ j then 1 else 0
    refine ⟨x, ?_, ?_⟩
    · -- The witness-preserving bridge turns all satisfied clauses into feasibility.
      exact (boolVector_mem_toZeroOneILP_feasibleSet_iff I τ).mpr hsatisfies
    · -- The same encoded witness strictly violates the distinguished clause.
      exact (C.notSatisfiedByIffObjectiveLtRhsOfBoolVector τ).mp hnotSatisfied
  · rintro ⟨x, hx, hviolation⟩
    have hbinary := (ZeroOneILPInstance.mem_feasibleSet_iff I.toZeroOneILP x).mp hx |>.1
    obtain ⟨τ, hτ⟩ := (ZeroOneILPInstance.binary_iff_exists_boolVector x).mp hbinary
    refine ⟨τ, ?_, ?_⟩
    · -- Re-encode the binary point and transport its feasibility to clause satisfaction.
      apply (boolVector_mem_toZeroOneILP_feasibleSet_iff I τ).mp
      rw [hτ]
      exact hx
    · -- Transport the strict violation to the decoded assignment.
      apply (C.notSatisfiedByIffObjectiveLtRhsOfBoolVector τ).mpr
      rw [hτ]
      exact hviolation

end SAT.Instance

namespace SAT.ClauseMatrix

open scoped Matrix

/-- The binary integer feasibility program obtained by decoding the rows of `A` as clauses and
translating the resulting SAT instance to a system of `≤` inequalities. -/
@[expose] def toZeroOneILP {m n : ℕ} (A : SAT.ClauseMatrix m n) : ZeroOneILPInstance :=
  (SAT.ClauseMatrix.toInstance A).toZeroOneILP

/-- The feasible `0/1` integer vectors of the program translated from the clause matrix `A`. -/
@[expose] def feasibleSet {m n : ℕ} (A : SAT.ClauseMatrix m n) : Set (Fin n → ℤ) :=
  (toZeroOneILP A).feasibleSet

/-- Membership in `feasibleSet A` is equivalent to having binary coordinates and satisfying the
stored matrix inequality of the translated program. -/
theorem mem_feasibleSet_iff
    {m n : ℕ} {A : SAT.ClauseMatrix m n} {x : Fin n → ℤ} :
    x ∈ feasibleSet A ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ (toZeroOneILP A).matrix *ᵥ x ≤ (toZeroOneILP A).rhs := by
  exact ZeroOneILPInstance.mem_feasibleSet_iff (toZeroOneILP A) x

/-- Every coordinate `j` of a vector in `feasibleSet A` is zero or one. -/
theorem feasible_binary
    {m n : ℕ} {A : SAT.ClauseMatrix m n} {x : Fin n → ℤ}
    (hx : x ∈ feasibleSet A) (j : Fin n) :
    x j = 0 ∨ x j = 1 :=
  (mem_feasibleSet_iff.mp hx).1 j

/-- The values of the clause objective for `C` attained on the feasible set of the binary integer
program translated from `A`. -/
@[expose] def objectiveValues {m n : ℕ} (A : SAT.ClauseMatrix m n) (C : SAT.Clause n) : Set ℤ :=
  C.objective '' feasibleSet A

/-- An integer `r` is an attained objective value exactly when some feasible binary vector for
`A` has clause objective `C.objective x = r`. -/
theorem mem_objectiveValues_iff
    {m n : ℕ} {A : SAT.ClauseMatrix m n} {C : SAT.Clause n} {r : ℤ} :
    r ∈ objectiveValues A C ↔
      ∃ x : Fin n → ℤ, x ∈ feasibleSet A ∧ C.objective x = r := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- For the binary integer program translated from the clause matrix `A`, a feasible
vector falsifying `C` exists if and only if the negated negative-literal count
`-(C.negativeCount : ℤ)` is the least attained value of the clause objective
on `A.feasibleSet`. -/
theorem exists_falsifying_feasible_iff_isLeast_objectiveValues
    {m n : ℕ}
    (A : SAT.ClauseMatrix m n)
    (C : SAT.Clause n) :
    (∃ x : Fin n → ℤ,
      x ∈ A.feasibleSet ∧ C.falsifiedBy x) ↔
      IsLeast (A.objectiveValues C) (-(C.negativeCount : ℤ)) := by
  -- Package the pointwise lower bound at the attained-value-set level for the `IsLeast` proof.
  have objectiveValues_lowerBound :
      ∀ {r : ℤ}, r ∈ A.objectiveValues C → -(C.negativeCount : ℤ) ≤ r := by
    intro r hr
    rcases mem_objectiveValues_iff.mp hr with ⟨x, hx, rfl⟩
    -- The shifted objective is a sum of nonnegative literal slacks on binary vectors.
    exact C.objectiveGeNegNegativeCountOfBinary (feasible_binary hx)
  constructor
  · rintro ⟨x, hx, hfalse⟩
    have hxBinary : ∀ j, x j = 0 ∨ x j = 1 := feasible_binary hx
    -- A feasible falsifying vector attains the binary minimum objective value exactly.
    have hobjective : C.objective x = -(C.negativeCount : ℤ) := by
      exact (SAT.Clause.objective_eq_neg_negativeCount_iff_falsifiedBy_of_binary C hxBinary).2
        hfalse
    refine ⟨mem_objectiveValues_iff.mpr ⟨x, hx, hobjective⟩, ?_⟩
    intro r hr
    exact objectiveValues_lowerBound hr
  · rintro ⟨hrmin, _⟩
    rcases mem_objectiveValues_iff.mp hrmin with ⟨x, hx, hobjective⟩
    have hxBinary : ∀ j, x j = 0 ∨ x j = 1 := feasible_binary hx
    -- Attaining the minimum objective forces every clause literal to be falsified.
    have hfalse : C.falsifiedBy x := by
      exact (SAT.Clause.objective_eq_neg_negativeCount_iff_falsifiedBy_of_binary C hxBinary).1
        hobjective
    exact ⟨x, hx, hfalse⟩

end SAT.ClauseMatrix
