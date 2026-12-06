/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Mul
public import ReasLib.Analysis.InverseProblems.FilterSeries
public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import ReasLib.Analysis.Normed.Operator.BoundedLinearMap

/-!
# Reconstruction from a singular-system filter series

The reconstruction series in (2.24) defines a continuous linear map from `H₂` to `H₁`
when the filter factor is uniformly bounded over all positive real arguments.
Varying the filter parameter gives a family of reconstruction operators.
-/

namespace ContinuousLinearMap.SingularSystem

universe u v i

/- vogel | Chap02.Theorem_2_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_19.Reconstruction
The (2.24) reconstruction series is a bounded linear map from `H₂` to `H₁`. -/
#check (_root_.ContinuousLinearMap.SingularSystem.isBoundedLinearMap_tsum_filterSeries :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} (S : SingularSystem K) (w : ℝ → ℝ),
    (∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) →
      IsBoundedLinearMap ℝ (fun g : H₂ ↦ ∑' j, S.filterSeries w g j))

/- The (2.24) reconstruction series is additive in the datum argument. -/
#check (_root_.ContinuousLinearMap.SingularSystem.map_add_tsum_filterSeries :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} (S : SingularSystem K) (w : ℝ → ℝ),
    (∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) →
      ∀ g h : H₂, (∑' j, S.filterSeries w (g + h) j) =
        (∑' j, S.filterSeries w g j) + (∑' j, S.filterSeries w h j))

/- The (2.24) reconstruction series is homogeneous in the datum argument. -/
#check (_root_.ContinuousLinearMap.SingularSystem.map_smul_tsum_filterSeries :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} (S : SingularSystem K) (w : ℝ → ℝ),
    (∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) →
      ∀ (c : ℝ) (g : H₂), (∑' j, S.filterSeries w (c • g) j) = c • (∑' j, S.filterSeries w g j))

/- The (2.24) reconstruction series defines a continuous map from `H₂` to `H₁`. -/
#check (_root_.ContinuousLinearMap.SingularSystem.continuous_tsum_filterSeries :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} (S : SingularSystem K) (w : ℝ → ℝ),
    (∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) →
      Continuous (fun g : H₂ ↦ ∑' j, S.filterSeries w g j))

/- The bundled reconstruction operator is defined by the singular-system filter series (2.24). -/
#check (_root_.ContinuousLinearMap.SingularSystem.reconstructionOperator :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂}, SingularSystem K → ∀ w : ℝ → ℝ,
    (∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) → H₂ →L[ℝ] H₁)

/- The family of reconstruction operators is obtained from (2.24) by varying the filter parameter. -/
#check (_root_.ContinuousLinearMap.SingularSystem.reconstructionFamily :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} {ι : Type i}, SingularSystem K → ∀ w : ι → ℝ → ℝ,
    (∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C) → ι → H₂ →L[ℝ] H₁)

/- Evaluating `S.reconstructionOperator w h_bound` gives the `tsum` of the filter series. -/
#check (_root_.ContinuousLinearMap.SingularSystem.reconstructionOperator_apply :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) (g : H₂),
    S.reconstructionOperator w h_bound g = ∑' j, S.filterSeries w g j)

/- Evaluating the reconstruction family at `α` recovers the corresponding reconstruction operator. -/
#check (_root_.ContinuousLinearMap.SingularSystem.reconstructionFamily_apply :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} {ι : Type i} (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C) (α : ι),
    S.reconstructionFamily w h_bound α = S.reconstructionOperator (w α) (h_bound α))

/- The reconstruction operator satisfies the Chapter 7 filter-series specification:
for each datum, the series converges to the operator value. -/
#check (_root_.ContinuousLinearMap.SingularSystem.hasFilterRepresentation_reconstructionOperator :
  ∀ {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C),
    S.HasFilterRepresentation w (S.reconstructionOperator w h_bound))

end ContinuousLinearMap.SingularSystem
