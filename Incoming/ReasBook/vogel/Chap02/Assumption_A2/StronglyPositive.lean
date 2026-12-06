/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.Positive

universe u

/- vogel | Chap02.Assumption_A2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Assumption_A2.StronglyPositive
A bounded operator `L` on a real inner product space is strongly positive if there exists
a constant `c0 > 0` such that `c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f` for every `f`.
-/
#check (@_root_.ContinuousLinearMap.IsStronglyPositive :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H], (H →L[ℝ] H) → Prop)

/- The defining equivalence rewrites strong positivity as the uniform lower bound. -/
#check (@_root_.ContinuousLinearMap.isStronglyPositive_iff :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : H →L[ℝ] H},
    L.IsStronglyPositive ↔
      ∃ c0 : ℝ, 0 < c0 ∧ ∀ f : H, c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f)

/- A proof of strong positivity yields a strictly positive constant for the same lower bound. -/
#check (@_root_.ContinuousLinearMap.IsStronglyPositive.exists_inner_lowerBound :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : H →L[ℝ] H},
    L.IsStronglyPositive →
      ∃ c0 : ℝ, 0 < c0 ∧ ∀ f : H, c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f)
