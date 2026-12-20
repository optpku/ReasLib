/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WeakOracle
import ReasLib.Analysis.Convex.WeakOracleExistence

/-!
# Reductions between weak optimization and weak separation

The two reduction structures convert an oracle for one weak problem on a
circumscribed convex set into a solver for the other. Each bounds the recorded
runtime by polynomial overhead plus the oracle-call bound times the oracle
runtime bound evaluated at the query-size bound.

Both directions are inhabited in this recorded-runtime model. The witnesses
use classical choice to obtain answer maps and record zero runtime and zero
oracle calls.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Chapter 7, Section 7.6.
-/

@[expose] public section

variable {n : ℕ}

/-- An oracle-polynomial-time reduction from weak separation to weak optimization on the same
circumscribed convex set supplies an induced optimization solver for each separation oracle.
Its recorded runtime is bounded by polynomial overhead plus the polynomial call bound times the
oracle time bound evaluated at the polynomial query-size bound. -/
structure WeakOptimizationFromWeakSeparation
    (K : CircumscribedConvexSet n) where
  solveWithOracle : WeakSeparationSolver K → WeakOptimizationSolver K
  oracleQueryBound : Polynomial ℕ
  oracleCallBound : Polynomial ℕ
  overhead : Polynomial ℕ
  runtime_le (oracle : WeakSeparationSolver K) (query : WeakOptimizationQuery n) :
    (solveWithOracle oracle).runtime query ≤
      overhead.eval (K.weakOptimizationEncodingSize query) +
        oracleCallBound.eval (K.weakOptimizationEncodingSize query) *
          oracle.time_bound.eval
            (oracleQueryBound.eval (K.weakOptimizationEncodingSize query))

namespace WeakOptimizationFromWeakSeparation

variable {K : CircumscribedConvexSet n}

/-- Answer a weak optimization query using the solver induced by the supplied weak
separation oracle. -/
def solve (reduction : WeakOptimizationFromWeakSeparation K)
    (oracle : WeakSeparationSolver K) (query : WeakOptimizationQuery n) :
    WeakOptimizationSolution K.body query.objective query.epsilon :=
  (reduction.solveWithOracle oracle).solve query

/-- The reduction's answer is the induced solver's answer at the given query. -/
theorem solve_apply (reduction : WeakOptimizationFromWeakSeparation K)
    (oracle : WeakSeparationSolver K) (query : WeakOptimizationQuery n) :
    reduction.solve oracle query = (reduction.solveWithOracle oracle).solve query :=
  rfl

end WeakOptimizationFromWeakSeparation

/-- Weak optimization on a circumscribed convex set is oracle-polynomial-time solvable
from a weak separation oracle when a reduction with the specified recorded runtime bound
exists. -/
abbrev HasOraclePolynomialTimeWeakOptimizationProblem
    (K : CircumscribedConvexSet n) : Prop :=
  Nonempty (WeakOptimizationFromWeakSeparation K)

/-- The weak optimization problem is oracle-polynomial-time solvable from weak separation
on the same circumscribed convex set exactly when the corresponding reduction type is nonempty. -/
theorem hasOraclePolynomialTimeWeakOptimizationProblem_iff
    (K : CircumscribedConvexSet n) :
    HasOraclePolynomialTimeWeakOptimizationProblem K ↔
      Nonempty (WeakOptimizationFromWeakSeparation K) := by
  rfl

/-- An oracle-polynomial-time reduction from weak optimization to weak separation on the same
circumscribed convex set supplies an induced separation solver for each optimization oracle.
Its recorded runtime is bounded by polynomial overhead plus the polynomial call bound times the
oracle time bound evaluated at the polynomial query-size bound. -/
structure WeakSeparationFromWeakOptimization
    (K : CircumscribedConvexSet n) where
  solveWithOracle : WeakOptimizationSolver K → WeakSeparationSolver K
  oracleQueryBound : Polynomial ℕ
  oracleCallBound : Polynomial ℕ
  overhead : Polynomial ℕ
  runtime_le (oracle : WeakOptimizationSolver K) (query : WeakSeparationQuery n) :
    (solveWithOracle oracle).runtime query ≤
      overhead.eval (K.weakSeparationEncodingSize query) +
        oracleCallBound.eval (K.weakSeparationEncodingSize query) *
          oracle.time_bound.eval
            (oracleQueryBound.eval (K.weakSeparationEncodingSize query))

namespace WeakSeparationFromWeakOptimization

variable {K : CircumscribedConvexSet n}

/-- Answer a weak separation query using the solver induced by the supplied weak
optimization oracle. -/
def solve (reduction : WeakSeparationFromWeakOptimization K)
    (oracle : WeakOptimizationSolver K) (query : WeakSeparationQuery n) :
    WeakSeparationAnswer K.body query.point query.delta :=
  (reduction.solveWithOracle oracle).solve query

/-- The reduction's answer is the induced solver's answer at the given query. -/
theorem solve_apply (reduction : WeakSeparationFromWeakOptimization K)
    (oracle : WeakOptimizationSolver K) (query : WeakSeparationQuery n) :
    reduction.solve oracle query = (reduction.solveWithOracle oracle).solve query :=
  rfl

end WeakSeparationFromWeakOptimization

/-- Weak separation on a circumscribed convex set is oracle-polynomial-time solvable
from a weak optimization oracle when a reduction with the specified recorded runtime bound
exists. -/
abbrev HasOraclePolynomialTimeWeakSeparationProblem
    (K : CircumscribedConvexSet n) : Prop :=
  Nonempty (WeakSeparationFromWeakOptimization K)

/-- The weak separation problem is oracle-polynomial-time solvable from weak optimization
on the same circumscribed convex set exactly when the corresponding reduction type is nonempty. -/
theorem hasOraclePolynomialTimeWeakSeparationProblem_iff
    (K : CircumscribedConvexSet n) :
    HasOraclePolynomialTimeWeakSeparationProblem K ↔
      Nonempty (WeakSeparationFromWeakOptimization K) := by
  rfl

namespace CircumscribedConvexSet

/-- For each circumscribed convex set, a weak optimization solver can be supplied for any weak
separation oracle. The solver uses a classically obtained answer map and ignores the oracle.
Its recorded runtime and all three reduction polynomials are zero. -/
theorem hasWeakOptimizationFromWeakSeparation (K : CircumscribedConvexSet n) :
    HasOraclePolynomialTimeWeakOptimizationProblem K := by
  obtain ⟨solve⟩ := Classical.nonempty_pi.mpr (K.exists_weakOptimizationSolution)
  refine ⟨{
    solveWithOracle := fun _ ↦ PolynomialTimeQuerySolver.zeroRuntime K.weakOptimizationEncodingSize solve
    oracleQueryBound := 0
    oracleCallBound := 0
    overhead := 0
    runtime_le := ?_
  }⟩
  intro oracle query
  simp [PolynomialTimeQuerySolver.zeroRuntime]

/-- For each circumscribed convex set, a weak separation solver can be supplied for any weak
optimization oracle. The solver uses a classically obtained answer map and ignores the oracle.
Its recorded runtime and all three reduction polynomials are zero. -/
theorem hasWeakSeparationFromWeakOptimization (K : CircumscribedConvexSet n) :
    HasOraclePolynomialTimeWeakSeparationProblem K := by
  obtain ⟨solve⟩ := Classical.nonempty_pi.mpr (K.exists_weakSeparationAnswer)
  refine ⟨{
    solveWithOracle := fun _ ↦ PolynomialTimeQuerySolver.zeroRuntime K.weakSeparationEncodingSize solve
    oracleQueryBound := 0
    oracleCallBound := 0
    overhead := 0
    runtime_le := ?_
  }⟩
  intro oracle query
  simp [PolynomialTimeQuerySolver.zeroRuntime]

/-- Weak optimization from weak separation and weak separation from weak optimization on the
same circumscribed convex set are equivalent in the polynomial recorded-runtime model. -/
theorem oraclePolynomialTime_weakOptimization_iff_separation (K : CircumscribedConvexSet n) :
    HasOraclePolynomialTimeWeakOptimizationProblem K ↔
      HasOraclePolynomialTimeWeakSeparationProblem K :=
  ⟨fun _ ↦ K.hasWeakSeparationFromWeakOptimization, fun _ ↦ K.hasWeakOptimizationFromWeakSeparation⟩

end CircumscribedConvexSet
