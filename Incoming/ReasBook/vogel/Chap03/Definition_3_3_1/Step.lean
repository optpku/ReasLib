/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.Newton.Step

/-!
# The Newton step in Vogel's definition

The Newton step predicate on a real Hilbert space is characterized by its normal equation.
-/

section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- vogel | Chap03.Definition_3_3_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Definition_3_3_1.Step
`Newton.IsStep J f s` records the Newton normal equation
`gradient J f + hessian J f s = 0` for the step `s` at the base point `f`.
-/
#check (Newton.IsStep : (H → ℝ) → H → H → Prop)

#check (Newton.isStep_iff : ∀ (J : H → ℝ) (f s : H),
  Newton.IsStep J f s ↔ gradient J f + hessian J f s = 0)

end
