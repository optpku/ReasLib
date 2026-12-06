/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.LineSearch.Profile

/-!
# The line-search profile

Restricting the objective to the line through the base point in the search
direction gives a real-valued function of the step parameter.
-/

section

universe u

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

/- vogel | Chap03.Definition_3_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Definition_3_2.Profile
The one-dimensional line-search profile `τ ↦ J (f_v + τ • p_v)`.
-/
#check (_root_.LineSearch.profile : (X → ℝ) → X → X → (ℝ → ℝ))

/- Evaluating `LineSearch.profile` recovers `J (f_v + τ • p_v)`. -/
#check (_root_.LineSearch.profile_apply : (J : X → ℝ) → (f_v p_v : X) → (τ : ℝ) →
    LineSearch.profile J f_v p_v τ = J (f_v + τ • p_v))

end
