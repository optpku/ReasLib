/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SingularValueDecay

/-!
# One-based singular values and algebraic square decay

The singular-value sequence of an infinite singular system starts at index
`1`. Its exact algebraic square-decay law prescribes the squared value at each
positive index.
-/

namespace ContinuousLinearMap.SingularSystem

universe u v

variable {H₁ : Type u} {H₂ : Type v}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/- vogel | Chap07.Remark_7_9 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_9.Scaling
Equation (7.49) is the exact algebraic square-decay condition
`sᵢ² = c * (i : ℝ) ^ (-p)` at every positive integer `i`. The sequence
`i ↦ sᵢ` starts with the first singular mode at `i = 1`, and each
positive index selects the internal natural index `i.natPred`.
-/
#check (_root_.ContinuousLinearMap.SingularSystem.hasAlgebraicSingularValueSquareDecay_iff :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (c p : ℝ),
    S.HasAlgebraicSingularValueSquareDecay h_length c p ↔
      ∀ i : ℕ+, S.singularValueSequence h_length i ^ 2 = c * (i : ℝ) ^ (-p))

#check (_root_.ContinuousLinearMap.SingularSystem.positiveIndex :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤), ℕ+ → S.Index)

#check (_root_.ContinuousLinearMap.SingularSystem.positiveIndex_apply :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (i : ℕ+),
    S.positiveIndex h_length i = S.natIndex h_length i.natPred)

#check (_root_.ContinuousLinearMap.SingularSystem.positiveIndex_one :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤),
    S.positiveIndex h_length 1 = S.natIndex h_length 0)

#check (_root_.ContinuousLinearMap.SingularSystem.positiveIndex_succPNat :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (n : ℕ),
    S.positiveIndex h_length n.succPNat = S.natIndex h_length n)

#check (_root_.ContinuousLinearMap.SingularSystem.singularValueSequence :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤), ℕ+ → ℝ)

#check (_root_.ContinuousLinearMap.SingularSystem.singularValueSequence_apply :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (i : ℕ+),
    S.singularValueSequence h_length i = S.singularValue (S.natIndex h_length i.natPred))

#check (_root_.ContinuousLinearMap.SingularSystem.HasAlgebraicSingularValueSquareDecay :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (c p : ℝ), Prop)

end ContinuousLinearMap.SingularSystem
