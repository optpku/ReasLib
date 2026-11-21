module

public import ReasLib.Complexity.NP
public import ReasLib.Complexity.AnswerReduction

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
