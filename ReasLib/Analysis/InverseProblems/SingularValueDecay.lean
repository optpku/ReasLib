/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.InnerProductSpace.SingularSystem

/-!
# Algebraic decay of squared singular values

For an infinite singular system, this module packages the exact power law
`sᵢ² = c i⁻ᵖ` for every positive index. The defining equivalence unfolds
the decay hypothesis into a pointwise formula that can be used in spectral
estimates.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace ContinuousLinearMap.SingularSystem

universe u v

variable {H₁ : Type u} {H₂ : Type v}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/-- An infinite singular system has exact algebraic square decay with parameters
`c` and `p` when the squared singular value at each positive index `i` equals
`c * (i : ℝ) ^ (-p)`. -/
abbrev HasAlgebraicSingularValueSquareDecay
    (S : SingularSystem K) (h_length : S.length = ⊤) (c p : ℝ) : Prop :=
  ∀ i : ℕ+, S.singularValueSequence h_length i ^ 2 = c * (i : ℝ) ^ (-p)

/-- Exact algebraic square decay is equivalent to the equality
`sᵢ² = c * (i : ℝ) ^ (-p)` at every positive index `i`. -/
@[simp] theorem hasAlgebraicSingularValueSquareDecay_iff
    (S : SingularSystem K) (h_length : S.length = ⊤) (c p : ℝ) :
    S.HasAlgebraicSingularValueSquareDecay h_length c p ↔
      ∀ i : ℕ+, S.singularValueSequence h_length i ^ 2 = c * (i : ℝ) ^ (-p) :=
  Iff.rfl

end ContinuousLinearMap.SingularSystem
