/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.LeastSquares

/-!
# Least-squares and minimum-norm solutions

Least-squares solutions minimize the residual norm and form an affine translate of the kernel
through any chosen solution. A minimum-norm least-squares solution minimizes the norm among
the points of that translate.
-/

universe u v w

/- Definition 2.16 (1). Least-squares solutions of `K f = g` are represented by the canonical
predicate `ContinuousLinearMap.IsLeastSquaresSolution`. -/
#check (@_root_.ContinuousLinearMap.IsLeastSquaresSolution :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂],
    (H₁ →L[𝕜] H₂) → H₂ → H₁ → Prop)

/- Definition 2.16 (2). If `f_ls` is a least-squares solution, then all least-squares solutions
are exactly the points of `AffineSubspace.mk' f_ls K.ker`. -/
#check (@_root_.ContinuousLinearMap.isLeastSquaresSolution_iff_mem_affineSubspace :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls f : H₁},
    K.IsLeastSquaresSolution g f_ls →
      (K.IsLeastSquaresSolution g f ↔ f ∈ AffineSubspace.mk' f_ls K.ker))

/- Definition 2.16 (3). The least-squares minimum-norm notion is represented by the existing
predicate `ContinuousLinearMap.IsLeastSquaresMinimumNormSolution`. -/
#check (@_root_.ContinuousLinearMap.IsLeastSquaresMinimumNormSolution :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NormedField 𝕜]
    [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂],
    (K : H₁ →L[𝕜] H₂) → (g : H₂) → (f : H₁) → Prop)

/- vogel | Chap02.Definition_2_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_16
Definition 2.16 (4). For a chosen least-squares solution `f_ls`, a vector `f` is a
least-squares minimum-norm solution of `K f = g` exactly when it is a least-squares solution and
its norm is minimal on `AffineSubspace.mk' f_ls K.ker`, expressed by `IsMinOn`. -/
#check (@_root_.ContinuousLinearMap.isLeastSquaresMinimumNormSolution_iff_isMinOn_norm_affineSubspace :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls f : H₁}
    (hls : K.IsLeastSquaresSolution g f_ls),
    K.IsLeastSquaresMinimumNormSolution g f ↔
      K.IsLeastSquaresSolution g f ∧
        IsMinOn (fun h : H₁ ↦ ‖h‖) (AffineSubspace.mk' f_ls K.ker) f)

/- Companion form of Definition 2.16 (4) unpacking
`ContinuousLinearMap.isLeastSquaresMinimumNormSolution_iff_isMinOn_norm_affineSubspace`
through `isMinOn_iff`. -/
#check (@_root_.ContinuousLinearMap.isLeastSquaresMinimumNormSolution_iff_norm_le_on_affineSubspace :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (K : H₁ →L[𝕜] H₂) (g : H₂) {f_ls f : H₁}
    (hls : K.IsLeastSquaresSolution g f_ls),
    K.IsLeastSquaresMinimumNormSolution g f ↔
      K.IsLeastSquaresSolution g f ∧
        ∀ h ∈ AffineSubspace.mk' f_ls K.ker, ‖f‖ ≤ ‖h‖)
