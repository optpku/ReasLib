/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.LeastSquares

/-!
# Least-squares solutions

Least-squares solutions minimize the residual norm, equivalently its square.
In inner product spaces their residuals are orthogonal to the range, so all
solutions have the same image and form an affine translate of the kernel
through any chosen solution.
-/

public section

universe u v w

/- The residual objective `‖K f - g‖` for the least-squares problem `K f = g`. -/
#check (@_root_.ContinuousLinearMap.leastSquaresObjective :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂],
    (H₁ →L[𝕜] H₂) → H₂ → H₁ → ℝ)

/- The defining formula for `ContinuousLinearMap.leastSquaresObjective`. -/
#check (@_root_.ContinuousLinearMap.leastSquaresObjective_apply :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁),
    K.leastSquaresObjective g f = ‖K f - g‖)

/- A vector `f` is a least-squares solution of `K f = g` when it minimizes the residual norm on
all of `H₁`. -/
#check (@_root_.ContinuousLinearMap.IsLeastSquaresSolution :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂],
    (H₁ →L[𝕜] H₂) → H₂ → H₁ → Prop)

/- The defining characterization of `ContinuousLinearMap.IsLeastSquaresSolution`. -/
#check (@_root_.ContinuousLinearMap.isLeastSquaresSolution_iff :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁),
    K.IsLeastSquaresSolution g f ↔ ∀ h : H₁, ‖K f - g‖ ≤ ‖K h - g‖)

/- Minimizing the squared residual recovers the same least-squares predicate as minimizing the
residual norm itself. -/
#check (@_root_.ContinuousLinearMap.isMinOn_residualNormSq_iff_isLeastSquaresSolution :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁),
    IsMinOn (fun h : H₁ ↦ ‖K h - g‖ ^ 2) Set.univ f ↔ K.IsLeastSquaresSolution g f)

/- vogel | Chap02.Definition_2_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_16.LeastSquares
All least-squares solutions form the affine subspace `AffineSubspace.mk' f_ls K.ker` through a
chosen least-squares solution `f_ls`. -/
#check (@_root_.ContinuousLinearMap.isLeastSquaresSolution_iff_mem_affineSubspace :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls f : H₁},
    K.IsLeastSquaresSolution g f_ls →
      (K.IsLeastSquaresSolution g f ↔ f ∈ AffineSubspace.mk' f_ls K.ker))
