module

public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-- A polynomial-time query solver bundles a dependent answer map and a recorded runtime
bounded by a polynomial in the query encoding size. The runtime is supplied independently
of evaluation of the answer map. -/
structure PolynomialTimeQuerySolver
    (Query : Type*) (Answer : Query → Type*) (encodingSize : Query → ℕ) where
  solve : (query : Query) → Answer query
  runtime : Query → ℕ
  time_bound : Polynomial ℕ
  runtime_le (query : Query) :
    runtime query ≤ time_bound.eval (encodingSize query)

namespace PolynomialTimeQuerySolver

variable {Query : Type*} {Answer : Query → Type*} {encodingSize : Query → ℕ}

/-- The explicit dependent answer map of a query solver. -/
def toFun (solver : PolynomialTimeQuerySolver Query Answer encodingSize) :
    (query : Query) → Answer query :=
  solver.solve

/-- The explicit function view evaluates to the solver's answer for the given query. -/
@[simp] theorem toFun_apply
    (solver : PolynomialTimeQuerySolver Query Answer encodingSize)
    (query : Query) :
    solver.toFun query = solver.solve query :=
  rfl

/-- The runtime recorded by a polynomial-time query solver is bounded by its polynomial time bound
evaluated on the query encoding size. -/
theorem runtime_le_eval
    (solver : PolynomialTimeQuerySolver Query Answer encodingSize)
    (query : Query) :
    solver.runtime query ≤ solver.time_bound.eval (encodingSize query) :=
  solver.runtime_le query

end PolynomialTimeQuerySolver

/-- The constant zero runtime is bounded by the zero polynomial on every
query size. -/
lemma zeroRuntimeLeZeroPolynomialEval
    {Query : Type*}
    (encodingSize : Query → ℕ) :
    ∀ query : Query, 0 ≤ (0 : Polynomial ℕ).eval (encodingSize query) := by
  intro query
  simp

/-- Package a dependent answer map with constant zero recorded runtime and zero time bound. -/
noncomputable def PolynomialTimeQuerySolver.zeroRuntime
    {Query : Type*} {Answer : Query → Type*} (encodingSize : Query → ℕ)
    (solve : (query : Query) → Answer query) :
    PolynomialTimeQuerySolver Query Answer encodingSize where
  solve := solve
  runtime := fun _ ↦ 0
  time_bound := 0
  runtime_le := zeroRuntimeLeZeroPolynomialEval encodingSize
