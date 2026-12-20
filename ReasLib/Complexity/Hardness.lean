/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Complexity.NP
public import ReasLib.Complexity.AnswerReduction

/-!
# NP-hard computational problems

A computational problem is NP-hard if every decision problem in NP
admits a polynomial-time answer reduction to it. For each source
problem, the reduction translates instances and recovers the source
Boolean answer from any solution of the translated instance.
`ComputationalProblem.isNPHard_iff` exposes this universal condition.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.3.3.
-/

@[expose] public section

/-- A computational problem `Q` is NP-hard when every decision problem in `NP`
admits a polynomial-time answer reduction to `Q`. -/
def ComputationalProblem.isNPHard (Q : ComputationalProblem) : Prop :=
  ∀ D : DecisionProblem, D.inNP → Nonempty (PolynomialTimeAnswerReduction D Q)

namespace ComputationalProblem

/-- `Q.isNPHard` means that every decision problem in `NP` admits a polynomial-time answer
reduction to `Q`. -/
theorem isNPHard_iff
    (Q : ComputationalProblem) :
    Q.isNPHard ↔
      ∀ D : DecisionProblem, D.inNP → Nonempty (PolynomialTimeAnswerReduction D Q) :=
  Iff.rfl

end ComputationalProblem
