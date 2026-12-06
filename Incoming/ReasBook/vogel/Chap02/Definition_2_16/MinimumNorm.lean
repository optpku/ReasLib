/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.LeastSquares

/-!
# Minimum-norm least-squares solutions

A least-squares solution minimizes the residual norm `‖K f - g‖` over the domain.
A minimum-norm least-squares solution also minimizes `‖f‖` among those residual minimizers.
-/

universe u v w

/- vogel | Chap02.Definition_2_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_16.MinimumNorm
A vector `f` is a least-squares minimum-norm solution for `K f = g` when it is a
least-squares solution and has minimal norm among all least-squares solutions. -/
#check (@_root_.ContinuousLinearMap.IsLeastSquaresMinimumNormSolution :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂],
    (K : H₁ →L[𝕜] H₂) → (g : H₂) → (f : H₁) → Prop)

/- Constructs evidence from a least-squares solution and the minimal-norm inequality
over all least-squares solutions. -/
#check (@_root_.ContinuousLinearMap.IsLeastSquaresMinimumNormSolution.ofLeastSquaresAndNormLE :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    {K : H₁ →L[𝕜] H₂} {g : H₂} {f : H₁},
    (hLeastSquares : K.IsLeastSquaresSolution g f) →
    (hNormLE : ∀ h : H₁, K.IsLeastSquaresSolution g h → ‖f‖ ≤ ‖h‖) →
    K.IsLeastSquaresMinimumNormSolution g f)

/- The defining characterization in terms of least-squares solvability at `f`
and the minimal-norm inequality. -/
#check (@_root_.ContinuousLinearMap.isLeastSquaresMinimumNormSolution_iff :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁),
    K.IsLeastSquaresMinimumNormSolution g f ↔
      K.IsLeastSquaresSolution g f ∧
        ∀ h : H₁, K.IsLeastSquaresSolution g h → ‖f‖ ≤ ‖h‖)
