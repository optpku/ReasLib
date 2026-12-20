/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Complexity.Hardness
public import ReasLib.Complexity.AnswerReduction

/-!
# NP-hardness and NP-completeness for decision problems

A decision problem is NP-hard if every problem in NP admits a polynomial-time
many-one reduction to it. It is NP-complete if it also belongs to NP. The module
packages the two conditions and gives equivalent ways to state them.

Each many-one reduction induces an answer reduction to the corresponding
computational problem, so NP-completeness of a decision problem implies
NP-hardness of its computational formulation.
-/

@[expose] public section

namespace DecisionProblem

/-- A decision problem `Q` is NP-hard when every decision problem in `NP` admits a
polynomial-time many-one reduction to `Q`. -/
def isNPHard (Q : DecisionProblem) : Prop :=
  ∀ D : DecisionProblem, D.inNP → Nonempty (PolynomialTimeManyOneReduction D Q)

/-- A witness packaging `NP` membership and NP-hardness for a decision problem. -/
structure IsNPComplete (Q : DecisionProblem) : Prop where
  inNP : Q.inNP
  isNPHard : Q.isNPHard

namespace IsNPComplete
variable {Q : DecisionProblem}
/-- Build an NP-completeness witness from separate `NP` membership and NP-hardness proofs. -/
def ofParts (h_inNP : Q.inNP) (h_isNPHard : Q.isNPHard) : DecisionProblem.IsNPComplete Q where
  inNP := h_inNP
  isNPHard := h_isNPHard
end IsNPComplete

/-- A decision problem `Q` is NP-complete if it belongs to `NP` and every decision problem
in `NP` admits a polynomial-time many-one reduction to `Q` preserving the correct yes-answer. -/
abbrev isNPComplete (Q : DecisionProblem) : Prop := DecisionProblem.IsNPComplete Q

/-- Expanding `Q.isNPComplete` exposes its `NP` membership and universal many-one reduction components. -/
theorem isNPComplete_spec (Q : DecisionProblem) :
    Q.isNPComplete ↔ Q.inNP ∧ ∀ D : DecisionProblem, D.inNP → Nonempty (PolynomialTimeManyOneReduction D Q) := by
  constructor
  · intro hQ
    exact ⟨hQ.inNP, hQ.isNPHard⟩
  · rintro ⟨h_inNP, h_isNPHard⟩
    exact IsNPComplete.ofParts h_inNP h_isNPHard

/-- Expanding `Q.isNPHard` recalls the canonical many-one reduction owner. -/
theorem isNPHard_def (Q : DecisionProblem) :
    Q.isNPHard = (∀ D : DecisionProblem, D.inNP → Nonempty (PolynomialTimeManyOneReduction D Q)) := by
  rfl

/-- `Q.isNPHard` means that every decision problem in `NP` admits a polynomial-time many-one reduction to `Q`. -/
theorem isNPHard_iff (Q : DecisionProblem) :
    Q.isNPHard ↔ ∀ D : DecisionProblem, D.inNP → Nonempty (PolynomialTimeManyOneReduction D Q) := by
  exact Iff.rfl

/-- Expanding `Q.isNPComplete` recalls its `NP` membership and hardness components. -/
theorem isNPComplete_def (Q : DecisionProblem) :
    Q.isNPComplete ↔ (Q.inNP ∧ Q.isNPHard) := by
  constructor
  · intro hQ
    exact ⟨hQ.inNP, hQ.isNPHard⟩
  · rintro ⟨h_inNP, h_isNPHard⟩
    exact IsNPComplete.ofParts h_inNP h_isNPHard

/-- `Q.isNPComplete` means that `Q` lies in `NP` and every decision problem in `NP` polynomial-time many-one reduces to `Q`. -/
theorem isNPComplete_iff (Q : DecisionProblem) :
    Q.isNPComplete ↔ Q.inNP ∧ ∀ D : DecisionProblem, D.inNP → Nonempty (PolynomialTimeManyOneReduction D Q) := by
  exact isNPComplete_spec Q

/-- Any NP-complete decision problem is NP-hard when viewed as a computational problem. -/
theorem isNPHard_of_isNPComplete {Q : DecisionProblem} :
    Q.isNPComplete → Q.toProblem.isNPHard := by
  intro hQ D hD
  rcases hQ.isNPHard D hD with ⟨f⟩
  exact ⟨f.toAnswerReduction⟩

end DecisionProblem
