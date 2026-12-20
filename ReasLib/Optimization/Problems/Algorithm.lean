/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.Basic

/-!
# Algorithms for abstract problems

An algorithm supplies an answer in the instance-dependent answer type for
every problem instance and assigns a natural-number running time to each
instance. The constructor takes these two functions directly, and the
solver witnesses that every instance has an answer.
-/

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
