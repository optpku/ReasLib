/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Complexity.QuerySolver
public import ReasLib.InformationTheory.EncodingSize

/-!
# Optimization and separation queries with rational input

An optimization query uses a rational coefficient vector and returns a real
feasible point maximizing its dot product over the given set. A separation
query either certifies membership or returns a valid inequality
`c ⬝ᵥ y ≤ 1` that the query point violates.

Both solver interfaces bound runtime by a polynomial in the encoding size
of the rational query vector.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 7.5.
-/

@[expose] public section

open WithLp
open scoped Matrix

namespace RationalLinearQuery

variable {n : ℕ}

/-- The rational query vector `π` viewed as a point of `ℝ^n`. -/
def point (π : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i ↦ (π i : ℝ)

/-- The real linear objective defined by the rational coefficient vector `π` on `ℝ^n`. -/
def objective
    (π : Fin n → ℚ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  point π ⬝ᵥ x

/-- Expanding `objective` yields the dot product with the coerced rational vector.
-/
theorem objective_eq_dotProduct
    (π : Fin n → ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    objective π x = point π ⬝ᵥ x := by
  rfl

/-- A solution to the rational linear optimization query `π` over `P` consists of a feasible point
whose objective value dominates every other feasible point. -/
structure OptimizationSolution
    (P : Set (EuclideanSpace ℝ (Fin n))) (π : Fin n → ℚ) where
  point : EuclideanSpace ℝ (Fin n)
  point_mem : point ∈ P
  is_optimal {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P → objective π x ≤ objective π point

/-- The real objective value attained by the optimizer for the rational query `π` over `P`. -/
def OptimizationSolution.objectiveValue
    {P : Set (EuclideanSpace ℝ (Fin n))} {π : Fin n → ℚ}
    (solution : OptimizationSolution P π) : ℝ :=
  objective π solution.point

/-- A polynomial-time optimization solver for `P` answers each rational objective query with an
optimal point, together with a polynomial runtime bound in the query encoding size. -/
abbrev OptimizationSolver (P : Set (EuclideanSpace ℝ (Fin n))) :=
  PolynomialTimeQuerySolver
    (Fin n → ℚ)
    (fun π ↦ OptimizationSolution P π)
    EncodingSize.rationalVector

/-- The point produced by a polynomial-time optimization solver lies in the feasible region. -/
theorem OptimizationSolver.solve_mem {P : Set (EuclideanSpace ℝ (Fin n))}
    (solver : OptimizationSolver P) (π : Fin n → ℚ) :
    (solver.solve π).point ∈ P :=
  (solver.solve π).point_mem

/-- The point produced by a polynomial-time optimization solver is optimal for the queried
rational objective over `P`. -/
theorem OptimizationSolver.solve_optimal {P : Set (EuclideanSpace ℝ (Fin n))}
    (solver : OptimizationSolver P) (π : Fin n → ℚ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) :
    objective π x ≤ objective π (solver.solve π).point :=
  (solver.solve π).is_optimal hx

/-- The runtime recorded by a polynomial-time optimization solver is bounded by its polynomial
time bound evaluated on the query encoding size. -/
theorem OptimizationSolver.runtime_le_eval {P : Set (EuclideanSpace ℝ (Fin n))}
    (solver : OptimizationSolver P) (π : Fin n → ℚ) :
    solver.runtime π ≤ solver.time_bound.eval (EncodingSize.rationalVector π) :=
  PolynomialTimeQuerySolver.runtime_le_eval solver π

/-- A separation result for a query `π` is either a proof that the query point lies in `S` or a
valid inequality `c ⬝ᵥ y ≤ 1` for `S` that is violated by `π`. -/
inductive SeparationResult (S : Set (EuclideanSpace ℝ (Fin n))) (π : Fin n → ℚ) : Type
  | inside (hmem : point π ∈ S) : SeparationResult S π
  | cut (c : EuclideanSpace ℝ (Fin n))
      (hvalid : ∀ y ∈ S, c ⬝ᵥ y ≤ 1)
      (hseparates : 1 < c ⬝ᵥ point π) : SeparationResult S π

/-- A polynomial-time separation solver for `S` answers each rational query by either certifying
membership or returning a separating inequality, together with a polynomial runtime bound in the
query encoding size. -/
abbrev SeparationSolver (S : Set (EuclideanSpace ℝ (Fin n))) :=
  PolynomialTimeQuerySolver
    (Fin n → ℚ)
    (fun π ↦ SeparationResult S π)
    EncodingSize.rationalVector

/-- The runtime recorded by a polynomial-time separation solver is bounded by its polynomial time
bound evaluated on the query encoding size. -/
theorem SeparationSolver.runtime_le_eval {S : Set (EuclideanSpace ℝ (Fin n))}
    (solver : SeparationSolver S) (π : Fin n → ℚ) :
    solver.runtime π ≤ solver.time_bound.eval (EncodingSize.rationalVector π) :=
  PolynomialTimeQuerySolver.runtime_le_eval solver π

end RationalLinearQuery
