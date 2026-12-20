/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Complexity.CoNP
public import ReasLib.Complexity.AnswerReduction

/-!
# Co-NP-hard and co-NP-complete decision problems

A decision problem is co-NP-hard if every problem in co-NP admits a
polynomial-time many-one reduction to it. It is co-NP-complete if it
is also in co-NP. The module packages these two conditions as a
witness and gives an equivalent statement using the universal
reduction property directly.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.3.3.
-/

@[expose] public section

/-- A decision problem `Q` is co-NP-hard when every decision problem in `co-NP` admits a
polynomial-time many-one reduction to `Q`. -/
def DecisionProblem.isCoNPHard (Q : DecisionProblem) : Prop :=
  ∀ D : DecisionProblem, D.inCoNP → Nonempty (PolynomialTimeManyOneReduction D Q)

namespace DecisionProblem

/-- A witness packaging co-NP membership and co-NP-hardness for a decision problem. -/
structure IsCoNPComplete (Q : DecisionProblem) : Prop where
  inCoNP : Q.inCoNP
  isCoNPHard : Q.isCoNPHard

namespace IsCoNPComplete

variable {Q : DecisionProblem}

/-- Build a co-NP-completeness witness from separate membership and hardness proofs. -/
def ofParts
    (h_inCoNP : Q.inCoNP)
    (h_isCoNPHard : Q.isCoNPHard) :
    DecisionProblem.IsCoNPComplete Q where
  inCoNP := h_inCoNP
  isCoNPHard := h_isCoNPHard

end IsCoNPComplete

/-- Definition 1.24: a decision problem is co-NP-complete when it has co-NP membership and
co-NP hardness. -/
abbrev isCoNPComplete (Q : DecisionProblem) : Prop :=
  DecisionProblem.IsCoNPComplete Q

/-- Expanding `Q.isCoNPComplete` exposes membership and universal reduction components. -/
theorem isCoNPComplete_spec
    (Q : DecisionProblem) :
    Q.isCoNPComplete ↔
      Q.inCoNP ∧
        ∀ D : DecisionProblem, D.inCoNP → Nonempty (PolynomialTimeManyOneReduction D Q) := by
  constructor
  · intro hQ
    exact ⟨hQ.inCoNP, hQ.isCoNPHard⟩
  · rintro ⟨h_inCoNP, h_isCoNPHard⟩
    exact IsCoNPComplete.ofParts h_inCoNP h_isCoNPHard

/-- `Q.isCoNPHard` means that every co-NP decision problem reduces to `Q`. -/
theorem isCoNPHard_iff
    (Q : DecisionProblem) :
    Q.isCoNPHard ↔
      ∀ D : DecisionProblem, D.inCoNP → Nonempty (PolynomialTimeManyOneReduction D Q) :=
  Iff.rfl

/-- Expanding `Q.isCoNPComplete` recalls its membership and hardness fields. -/
theorem isCoNPComplete_def
    (Q : DecisionProblem) :
    Q.isCoNPComplete ↔ (Q.inCoNP ∧ Q.isCoNPHard) := by
  constructor
  · intro hQ
    exact ⟨hQ.inCoNP, hQ.isCoNPHard⟩
  · rintro ⟨h_inCoNP, h_isCoNPHard⟩
    exact IsCoNPComplete.ofParts h_inCoNP h_isCoNPHard

/-- `Q.isCoNPComplete` means that `Q` lies in co-NP and every co-NP problem reduces to it. -/
theorem isCoNPComplete_iff
    (Q : DecisionProblem) :
    Q.isCoNPComplete ↔
      Q.inCoNP ∧
        ∀ D : DecisionProblem, D.inCoNP → Nonempty (PolynomialTimeManyOneReduction D Q) :=
  isCoNPComplete_spec Q

end DecisionProblem
