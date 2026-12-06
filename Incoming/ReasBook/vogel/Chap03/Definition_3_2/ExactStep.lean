/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.LineSearch.ExactStep

universe u

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

/- vogel | Chap03.Definition_3_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Definition_3_2.ExactStep
A step size `τ` solves the source line-search problem
`min_{σ > 0} J (f_v + σ • p_v)` when it is positive and minimizes the
line-search profile on the positive ray. -/
#check (_root_.LineSearch.IsExactStep : (J : X → ℝ) → (f_v p_v : X) → (τ : ℝ) → Prop)

/- A source exact line-search step is exactly a positive minimizer of the
profile on `Set.Ioi (0 : ℝ)`. -/
#check (@_root_.LineSearch.isExactStep_iff X _ _ :
  ∀ {J : X → ℝ} {f_v p_v : X} {τ : ℝ},
    LineSearch.IsExactStep J f_v p_v τ ↔
      0 < τ ∧ IsMinOn (LineSearch.profile J f_v p_v) (Set.Ioi (0 : ℝ)) τ)

/- An exact line-search step is admissible for the positive-ray problem. -/
#check (@_root_.LineSearch.IsExactStep.pos X _ _ :
  ∀ {J : X → ℝ} {f_v p_v : X} {τ : ℝ},
    (hτ : LineSearch.IsExactStep J f_v p_v τ) → 0 < τ)

/- An exact line-search step belongs to the positive ray `Set.Ioi (0 : ℝ)`. -/
#check (@_root_.LineSearch.IsExactStep.mem_Ioi X _ _ :
  ∀ {J : X → ℝ} {f_v p_v : X} {τ : ℝ},
    (hτ : LineSearch.IsExactStep J f_v p_v τ) → τ ∈ Set.Ioi (0 : ℝ))

/- An exact line-search step gives the canonical minimizer surface on the
positive ray. -/
#check (@_root_.LineSearch.IsExactStep.isMinOn X _ _ :
  ∀ {J : X → ℝ} {f_v p_v : X} {τ : ℝ},
    (hτ : LineSearch.IsExactStep J f_v p_v τ) →
      IsMinOn (LineSearch.profile J f_v p_v) (Set.Ioi (0 : ℝ)) τ)
