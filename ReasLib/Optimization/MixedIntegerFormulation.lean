module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic

open scoped BigOperators

@[expose] public section

/-- A mixed-integer linear extended formulation for maximizing a function over a feasible set.
Each original feasible point lifts to an extended feasible vector, and each extended feasible
vector projects to an original feasible point, with the same objective value in both directions. -/
structure MixedIntegerLinearFormulation (n : ℕ) (P : Set (Fin n → ℝ))
    (objective : (Fin n → ℝ) → ℝ) where
  vars : ℕ
  constraints : ℕ
  xEmbedding : Fin n ↪ Fin vars
  integerVars : Finset (Fin vars)
  A : Matrix (Fin constraints) (Fin vars) ℝ
  b : Fin constraints → ℝ
  c : Fin vars → ℝ
  of_original :
    ∀ ⦃x : Fin n → ℝ⦄, x ∈ P →
      ∃ y : Fin vars → ℝ,
        (∀ j ∈ integerVars, ∃ z : ℤ, y j = (z : ℝ)) ∧
        (∀ i, y (xEmbedding i) = x i) ∧
        (∀ r, (A.mulVec y) r ≤ b r) ∧
        objective x = ∑ j, c j * y j
  to_original :
    ∀ ⦃y : Fin vars → ℝ⦄,
      (∀ j ∈ integerVars, ∃ z : ℤ, y j = (z : ℝ)) →
      (∀ r, (A.mulVec y) r ≤ b r) →
      (fun i ↦ y (xEmbedding i)) ∈ P ∧
        objective (fun i ↦ y (xEmbedding i)) = ∑ j, c j * y j

namespace MixedIntegerLinearFormulation

variable {n : ℕ} {P : Set (Fin n → ℝ)} {objective : (Fin n → ℝ) → ℝ}

/-- The extended vectors with integer values at the declared positions and satisfying every
matrix row inequality. -/
def feasibleSet (F : MixedIntegerLinearFormulation n P objective) : Set (Fin F.vars → ℝ) :=
  {y | (∀ j ∈ F.integerVars, ∃ z : ℤ, y j = (z : ℝ)) ∧
    (∀ r, (F.A.mulVec y) r ≤ F.b r)}

/-- Read the original coordinates of an extended vector along the coordinate embedding. -/
def project (F : MixedIntegerLinearFormulation n P objective) (y : Fin F.vars → ℝ) :
    Fin n → ℝ :=
  fun i ↦ y (F.xEmbedding i)

/-- Evaluate the linear objective of the extended formulation at an extended vector. -/
def objectiveValue (F : MixedIntegerLinearFormulation n P objective) (y : Fin F.vars → ℝ) : ℝ :=
  ∑ j, F.c j * y j

/-- Extended feasibility is equivalent to the declared integrality and row inequality conditions. -/
theorem mem_feasibleSet (F : MixedIntegerLinearFormulation n P objective) {y : Fin F.vars → ℝ} :
    y ∈ F.feasibleSet ↔ (∀ j ∈ F.integerVars, ∃ z : ℤ, y j = (z : ℝ)) ∧
      (∀ r, (F.A.mulVec y) r ≤ F.b r) :=
  Iff.rfl

/-- An original point is feasible exactly when it is the projection of an extended feasible
vector. -/
theorem mem_iff_exists_feasible_project (F : MixedIntegerLinearFormulation n P objective)
    {x : Fin n → ℝ} : x ∈ P ↔ ∃ y ∈ F.feasibleSet, F.project y = x := by
  constructor
  · intro hx
    obtain ⟨y, hyInt, hyCoord, hyRows, _⟩ := F.of_original hx
    exact ⟨y, (F.mem_feasibleSet).2 ⟨hyInt, hyRows⟩, funext hyCoord⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyInt, hyRows⟩ := (F.mem_feasibleSet).1 hy
    exact (F.to_original hyInt hyRows).1

end MixedIntegerLinearFormulation
