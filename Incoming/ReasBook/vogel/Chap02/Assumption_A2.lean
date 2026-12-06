/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.Positive

universe u

/- vogel | Chap02.Assumption_A2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Assumption_A2
Assumption A2. A bounded operator `L` on the real Hilbert space `H` is self-adjoint and
strongly positive. The lower bound (2.55) is `c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f` for every
`f : H`, with one constant `c0 > 0`.
-/
#check (@_root_.ContinuousLinearMap.SelfAdjointStronglyPositive :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    (H →L[ℝ] H) → Prop)

#check (@_root_.ContinuousLinearMap.selfAdjointStronglyPositive_iff :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : H →L[ℝ] H),
    L.SelfAdjointStronglyPositive ↔
      IsSelfAdjoint L ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∀ f : H, c0 * ‖f‖ ^ 2 ≤ inner ℝ (L f) f)
