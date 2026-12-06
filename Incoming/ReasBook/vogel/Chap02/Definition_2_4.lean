/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Applications.Tikhonov.Functional

universe u v w

/- vogel | Chap02.Definition_2_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_4
Definition 2.4. The generalized Tikhonov functional `f ↦ ρ (K f, g) + α * J f` for a bounded linear
operator `K`, datum `g`, discrepancy functional `ρ`, penalty functional `J`, and parameter
`α`.
-/
#check (@_root_.ContinuousLinearMap.generalizedTikhonovFunctional :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) (ρ : H₂ × H₂ → ℝ) (J : H₁ → ℝ) (α : ℝ), H₁ → ℝ)

/- Definition 2.4-extra-1. The defining formula for
`ContinuousLinearMap.generalizedTikhonovFunctional`, namely
`f ↦ ρ (K f, g) + α * J f`. Unfolding the objective at `f` makes the two sides
definitionally equal.
-/
#check (@_root_.ContinuousLinearMap.generalizedTikhonovFunctional_def :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) (ρ : H₂ × H₂ → ℝ) (J : H₁ → ℝ) (α : ℝ) (f : H₁),
    K.generalizedTikhonovFunctional g ρ J α f = ρ (K f, g) + α * J f)
