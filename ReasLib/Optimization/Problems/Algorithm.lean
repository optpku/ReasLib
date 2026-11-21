module

public import ReasLib.Optimization.Problems.Basic

@[expose] public section

namespace Problem

/-- An algorithm for `P` consists of an explicit procedure producing an answer for every
instance of `P`, together with a natural-number runtime function for each instance. -/
structure Algorithm (P : Problem) where
  solve : (i : P.instanceOf) → P.answers i
  runTime : P.instanceOf → Nat

namespace Algorithm

variable {P : Problem}

/-- Build an algorithm for `P` from an explicit solver and an explicit running-time function. -/
def ofSolver
    (solve : (i : P.instanceOf) → P.answers i)
    (runTime : P.instanceOf → Nat) :
    Algorithm P where
  solve := solve
  runTime := runTime

/-- `ofSolver` returns the solver used to build the algorithm. -/
@[simp] theorem ofSolver_solve
    (solve : (i : P.instanceOf) → P.answers i)
    (runTime : P.instanceOf → Nat)
    (i : P.instanceOf) :
    (ofSolver solve runTime).solve i = solve i :=
  rfl

/-- `ofSolver` returns the running-time function used to build the algorithm. -/
@[simp] theorem ofSolver_runTime
    (solve : (i : P.instanceOf) → P.answers i)
    (runTime : P.instanceOf → Nat)
    (i : P.instanceOf) :
    (ofSolver solve runTime).runTime i = runTime i :=
  rfl

/-- An algorithm supplies an inhabitant of the answer family for every instance of `P`. -/
theorem exists_output
    (algorithm : Algorithm P)
    (i : P.instanceOf) :
    Nonempty (P.answers i) :=
  ⟨algorithm.solve i⟩

end Algorithm

end Problem

end
