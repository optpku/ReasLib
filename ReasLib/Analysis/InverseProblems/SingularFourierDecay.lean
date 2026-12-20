/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.InnerProductSpace.SingularSystem

/-!
# Algebraic decay of singular Fourier coefficients

For an infinite singular system, the generalized Fourier coefficients of a vector
are its inner products with the right singular vectors. Positive integer indexing
starts with the singular vector at internal index zero. The exact algebraic decay
condition requires the squared coefficient at each positive index `i` to equal
`b * (i : ℝ) ^ (-q)`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace ContinuousLinearMap.SingularSystem

universe u v

variable {H₁ : Type u} {H₂ : Type v}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/-- The generalized Fourier coefficients of `fTrue` along the right singular
vectors of `S`, indexed by positive integers with `i = 1` corresponding to the
first singular mode. -/
@[expose]
def generalizedFourierCoefficientSequence
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) : ℕ+ → ℝ :=
  fun i ↦ inner ℝ (S.rightBasis (S.positiveIndex h_length i) : H₁) fTrue

/-- The coefficient at positive index `i` uses the right singular vector at
natural index `i.natPred`. -/
@[simp] theorem generalizedFourierCoefficientSequence_apply
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) (i : ℕ+) :
    S.generalizedFourierCoefficientSequence h_length fTrue i =
      inner ℝ (S.rightBasis (S.natIndex h_length i.natPred) : H₁) fTrue := by
  simp [generalizedFourierCoefficientSequence]

/-- The generalized Fourier coefficients of `fTrue` along the right singular
vectors of the infinite singular system `S` have squares equal to
`b * (i : ℝ) ^ (-q)` at every positive index `i`. -/
abbrev HasAlgebraicFourierCoefficientSquareDecay
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁)
    (b q : ℝ) : Prop :=
  ∀ i : ℕ+,
    S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 =
      b * (i : ℝ) ^ (-q)

/-- Exact algebraic square decay of the right singular coefficients is equivalent
to their squares equaling `b * (i : ℝ) ^ (-q)` at every positive index `i`. -/
@[simp] theorem hasAlgebraicFourierCoefficientSquareDecay_iff
    (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) (b q : ℝ) :
    S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q ↔
      ∀ i : ℕ+,
        S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 =
          b * (i : ℝ) ^ (-q) :=
  Iff.rfl

end ContinuousLinearMap.SingularSystem
