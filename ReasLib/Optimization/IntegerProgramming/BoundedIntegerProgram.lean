/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Image
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Bounds.Defs

/-!
# Bounded integer programs with equality constraints

A bounded integer program minimizes an integral linear objective over
integer vectors satisfying a system of equalities and coordinatewise
bounds. A feasible vector is optimal when its objective value is the
least attained value. An improving direction keeps the translated
point feasible and strictly decreases the objective, thereby certifying
that the original point is suboptimal.
-/

open scoped Matrix

variable {m n : ℕ}

public section

/-- A bounded integer program consists of an integral objective vector, an integral equality
constraint system, and integral lower and upper bounds on the decision vector. -/
structure BoundedIntegerProgram (m n : ℕ) where
  objective : Fin n → ℤ
  constraintMatrix : Matrix (Fin m) (Fin n) ℤ
  constraintRhs : Fin m → ℤ
  lowerBound : Fin n → ℤ
  upperBound : Fin n → ℤ

namespace BoundedIntegerProgram

/-- Construct a bounded integer program from its objective, equality-constraint, and bound data. -/
def ofCoefficients (objective : Fin n → ℤ)
    (constraintMatrix : Matrix (Fin m) (Fin n) ℤ)
    (constraintRhs : Fin m → ℤ)
    (lowerBound upperBound : Fin n → ℤ) : BoundedIntegerProgram m n :=
  { objective := objective, constraintMatrix := constraintMatrix,
    constraintRhs := constraintRhs, lowerBound := lowerBound, upperBound := upperBound }

/-- The feasible set of `P` consists of the integer vectors satisfying the equality constraints
and coordinatewise box bounds. -/
def feasibleSet (P : BoundedIntegerProgram m n) : Set (Fin n → ℤ) :=
  {x | P.constraintMatrix *ᵥ x = P.constraintRhs ∧ P.lowerBound ≤ x ∧ x ≤ P.upperBound}

/-- Membership in `P.feasibleSet` is exactly the displayed system of equality and box constraints. -/
theorem mem_feasibleSet_iff (P : BoundedIntegerProgram m n) (x : Fin n → ℤ) :
    x ∈ P.feasibleSet ↔ P.constraintMatrix *ᵥ x = P.constraintRhs ∧
      P.lowerBound ≤ x ∧ x ≤ P.upperBound := by rfl

/-- The objective value of `x` for `P` is the dot product `P.objective ⬝ᵥ x`. -/
def objectiveValue (P : BoundedIntegerProgram m n) (x : Fin n → ℤ) : ℤ :=
  P.objective ⬝ᵥ x

/-- Unfolding equation for `P.objectiveValue`. -/
theorem objectiveValue_def (P : BoundedIntegerProgram m n) (x : Fin n → ℤ) :
    P.objectiveValue x = P.objective ⬝ᵥ x := by rfl

/-- The set of objective values attained by feasible integer vectors of `P`. -/
def objectiveValues (P : BoundedIntegerProgram m n) : Set ℤ :=
  P.objectiveValue '' P.feasibleSet

/-- Membership in `P.objectiveValues` means that some feasible integer vector attains the value. -/
theorem mem_objectiveValues_iff (P : BoundedIntegerProgram m n) (z : ℤ) :
    z ∈ P.objectiveValues ↔ ∃ x : Fin n → ℤ, x ∈ P.feasibleSet ∧ P.objectiveValue x = z := by rfl

/-- An integer vector is optimal for `P` when it is feasible and its objective value is least in
`P.objectiveValues`. -/
def isOptimalSolution (P : BoundedIntegerProgram m n) (x : Fin n → ℤ) : Prop :=
  x ∈ P.feasibleSet ∧ IsLeast P.objectiveValues (P.objectiveValue x)

/-- The optimality predicate unfolds to feasibility together with a least attained objective value. -/
theorem isOptimalSolution_iff (P : BoundedIntegerProgram m n) (x : Fin n → ℤ) :
    P.isOptimalSolution x ↔ x ∈ P.feasibleSet ∧
      IsLeast P.objectiveValues (P.objectiveValue x) := by rfl

namespace isOptimalSolution

/-- An optimal solution of `P` belongs to `P.feasibleSet`. -/
theorem mem_feasibleSet {P : BoundedIntegerProgram m n} {x : Fin n → ℤ}
    (hx : P.isOptimalSolution x) : x ∈ P.feasibleSet := hx.1

/-- An optimal solution of `P` attains a least element of `P.objectiveValues`. -/
theorem objectiveIsLeast {P : BoundedIntegerProgram m n} {x : Fin n → ℤ}
    (hx : P.isOptimalSolution x) : IsLeast P.objectiveValues (P.objectiveValue x) := hx.2

end isOptimalSolution

/-- `P` has an optimal solution when some feasible integer vector attains a least value in
`P.objectiveValues`. -/
def hasOptimalSolution (P : BoundedIntegerProgram m n) : Prop :=
  ∃ x, P.isOptimalSolution x

/-- The existence predicate unfolds to an existential optimal solution. -/
theorem hasOptimalSolution_iff (P : BoundedIntegerProgram m n) :
    P.hasOptimalSolution ↔ ∃ x, P.isOptimalSolution x := by rfl

/-- A direction at a feasible point is improving when the translated point remains feasible and
strictly decreases the objective value. -/
structure isImprovingDirection
    (P : BoundedIntegerProgram m n)
    (x₀ z : Fin n → ℤ) : Prop where
  /-- The base point is feasible for `P`. -/
  mem_feasibleSet : x₀ ∈ P.feasibleSet
  /-- The translated point is feasible for `P`. -/
  add_mem_feasibleSet : x₀ + z ∈ P.feasibleSet
  /-- The translated point has strictly smaller objective value. -/
  objectiveValue_lt : P.objectiveValue (x₀ + z) < P.objectiveValue x₀

/-- The improving-direction predicate is equivalent to its three defining conditions. -/
theorem isImprovingDirection_iff
    (P : BoundedIntegerProgram m n)
    (x₀ z : Fin n → ℤ) :
    P.isImprovingDirection x₀ z ↔
      x₀ ∈ P.feasibleSet ∧
        x₀ + z ∈ P.feasibleSet ∧
        P.objectiveValue (x₀ + z) < P.objectiveValue x₀ := by
  constructor
  · intro hz
    exact ⟨hz.mem_feasibleSet, hz.add_mem_feasibleSet, hz.objectiveValue_lt⟩
  · rintro ⟨hx₀, hx₀z, hobj⟩
    exact ⟨hx₀, hx₀z, hobj⟩

namespace isImprovingDirection

/-- Construct an improving direction from feasibility and strict objective decrease. -/
def ofConditions
    {P : BoundedIntegerProgram m n}
    {x₀ z : Fin n → ℤ}
    (hx₀ : x₀ ∈ P.feasibleSet)
    (hx₀z : x₀ + z ∈ P.feasibleSet)
    (hobj : P.objectiveValue (x₀ + z) < P.objectiveValue x₀) :
    P.isImprovingDirection x₀ z :=
  { mem_feasibleSet := hx₀
    add_mem_feasibleSet := hx₀z
    objectiveValue_lt := hobj }

/-- The translated point of an improving direction attains an objective value of `P`. -/
theorem add_objectiveValue_mem_objectiveValues
    {P : BoundedIntegerProgram m n}
    {x₀ z : Fin n → ℤ}
    (hz : P.isImprovingDirection x₀ z) :
    P.objectiveValue (x₀ + z) ∈ P.objectiveValues :=
  (P.mem_objectiveValues_iff (P.objectiveValue (x₀ + z))).2
    ⟨x₀ + z, hz.add_mem_feasibleSet, rfl⟩

/-- An improving direction proves that its base point is not optimal. -/
theorem not_isOptimalSolution
    {P : BoundedIntegerProgram m n}
    {x₀ z : Fin n → ℤ}
    (hz : P.isImprovingDirection x₀ z) :
    ¬ P.isOptimalSolution x₀ := by
  intro hx₀
  have hleast : IsLeast P.objectiveValues (P.objectiveValue x₀) :=
    BoundedIntegerProgram.isOptimalSolution.objectiveIsLeast hx₀
  have hle : P.objectiveValue x₀ ≤ P.objectiveValue (x₀ + z) :=
    hleast.2 (add_objectiveValue_mem_objectiveValues hz)
  exact (not_le_of_gt hz.objectiveValue_lt) hle

end isImprovingDirection

end BoundedIntegerProgram

end
