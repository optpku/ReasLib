/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.FilterSeries.Basic
public import ReasLib.Analysis.InverseProblems.SingularValueDecay

/-!
# Singular Fourier coefficients and filter representations

The generalized Fourier coefficients of a vector are its inner products with the right
singular vectors, indexed from one for an infinite singular system.
A filter-series representation specifies the sum of the filtered singular expansion
at each datum, with the Tikhonov filter as a special case.
-/

namespace ContinuousLinearMap.SingularSystem

universe u v

variable {H₁ : Type u} {H₂ : Type v}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

#check (_root_.ContinuousLinearMap.SingularSystem.generalizedFourierCoefficientSequence :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁), ℕ+ → ℝ)

#check (_root_.ContinuousLinearMap.SingularSystem.generalizedFourierCoefficientSequence_apply :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) (i : ℕ+),
    S.generalizedFourierCoefficientSequence h_length fTrue i =
      inner ℝ (S.rightBasis (S.natIndex h_length i.natPred) : H₁) fTrue)

#check (_root_.ContinuousLinearMap.SingularSystem.HasAlgebraicFourierCoefficientSquareDecay :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) (b q : ℝ), Prop)

/- vogel | Chap07.Remark_7_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_12.SingularSystem
The generalized Fourier coefficients of `fTrue` along the right singular
vectors of `S` satisfy the Chapter 7 algebraic square-decay law from `(7.53)`. -/
#check (_root_.ContinuousLinearMap.SingularSystem.hasAlgebraicFourierCoefficientSquareDecay_iff :
  ∀ (S : SingularSystem K) (h_length : S.length = ⊤) (fTrue : H₁) (b q : ℝ),
    S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q ↔
      ∀ i : ℕ+, S.generalizedFourierCoefficientSequence h_length fTrue i ^ 2 =
        b * (i : ℝ) ^ (-q))

#check (_root_.ContinuousLinearMap.SingularSystem.filterSeries :
  ∀ (S : SingularSystem K) (w : ℝ → ℝ) (g : H₂), S.Index → H₁)

#check (_root_.ContinuousLinearMap.SingularSystem.filterSeries_apply :
  ∀ (S : SingularSystem K) (w : ℝ → ℝ) (g : H₂) (j : S.Index),
    S.filterSeries w g j =
      (((w (S.singularValue j ^ 2) / S.singularValue j) *
          inner ℝ (S.leftBasis j : H₂) g) •
        (S.rightBasis j : H₁)))

#check (_root_.ContinuousLinearMap.SingularSystem.HasFilterRepresentation :
  ∀ (S : SingularSystem K) (w : ℝ → ℝ) (R : H₂ →L[ℝ] H₁), Prop)

#check (_root_.ContinuousLinearMap.SingularSystem.hasFilterRepresentation_iff :
  ∀ (S : SingularSystem K) (w : ℝ → ℝ) (R : H₂ →L[ℝ] H₁),
    S.HasFilterRepresentation w R ↔ ∀ g : H₂, HasSum (S.filterSeries w g) (R g))

/- The reconstruction operator `R` has the Tikhonov filter-series
representation `(7.36)` relative to `S`. -/
#check (_root_.ContinuousLinearMap.SingularSystem.HasTikhonovFilterRepresentation :
  ∀ (S : SingularSystem K) (α : ℝ) (R : H₂ →L[ℝ] H₁), Prop)

#check (_root_.ContinuousLinearMap.SingularSystem.hasTikhonovFilterRepresentation_iff :
  ∀ (S : SingularSystem K) (α : ℝ) (R : H₂ →L[ℝ] H₁),
    S.HasTikhonovFilterRepresentation α R ↔
      ∀ g : H₂, HasSum (S.filterSeries (SpectralFilter.tikhonov α) g) (R g))

#check (@_root_.ContinuousLinearMap.SingularSystem.HasFilterRepresentation.hasSum :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} {S : SingularSystem K} {w : ℝ → ℝ} {R : H₂ →L[ℝ] H₁}
    (hR : S.HasFilterRepresentation w R) (g : H₂), HasSum (S.filterSeries w g) (R g))

#check (@_root_.ContinuousLinearMap.SingularSystem.HasTikhonovFilterRepresentation.hasSum :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} {S : SingularSystem K} {α : ℝ} {R : H₂ →L[ℝ] H₁}
    (hR : S.HasTikhonovFilterRepresentation α R) (g : H₂),
    HasSum (S.filterSeries (SpectralFilter.tikhonov α) g) (R g))

end ContinuousLinearMap.SingularSystem
