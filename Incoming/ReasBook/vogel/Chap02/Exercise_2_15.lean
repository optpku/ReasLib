/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.FilterConvergence

/-!
# Vogel, Exercise 2.15

The exercise asks for a proof of Theorem 2.19: bounded linearity of the filter
reconstruction family and convergence to the kernel-orthogonal inverse on the range.
-/

open Filter
open scoped Topology

namespace ContinuousLinearMap.SingularSystem

universe u v w

/- vogel | Chap02.Exercise_2_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Exercise_2_15

Exercise 2.15 (1). The first clause of Theorem 2.19 asks for bounded linearity of
each reconstruction operator under the per-parameter bound on the filter factor. -/
#check (_root_.ContinuousLinearMap.SingularSystem.reconstructionFamily_isLinear :
    ∀ {H₁ : Type u} {H₂ : Type v} {ι : Type w}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C),
    FilterRegularization.IsLinear ℝ (fun α g ↦ S.reconstructionFamily w h_bound α g))

/- Exercise 2.15 (2). The second clause of Theorem 2.19 asks for convergence to the
kernel-orthogonal inverse on the range under the multiplier bound and the stated limits. -/
#check (_root_.ContinuousLinearMap.SingularSystem.reconstructionFamily_convergesTo_rangeInverse :
    ∀ {H₁ : Type u} {H₂ : Type v} {ι : Type w}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {K : H₁ →L[ℝ] H₂} (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (_hM0 : 0 ≤ M) (_hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (_h_choice : Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (_h_pointwise : ∀ s : ℝ, 0 < s → Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (_h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)),
    FilterRegularization.ConvergesTo K
      (fun α g ↦ S.reconstructionFamily w h_bound α g)
      (fun g ↦ (K.kerOrthogonalEquivRange.symm g : H₁)))

end ContinuousLinearMap.SingularSystem
