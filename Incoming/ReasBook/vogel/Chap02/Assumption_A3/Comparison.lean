/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Normed.Operator.BoundedLinearMap

/-!
# Bundling bounded linear maps

Bundling a bounded linear map preserves its value at each input. Unbundling
a continuous linear map and bundling it again recovers the original operator.
-/

universe u v w

/- vogel | Chap02.Assumption_A3 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Assumption_A3.Comparison
Evaluating the bundled operator associated to `hf` recovers the original map.
-/
#check (@_root_.IsBoundedLinearMap.toContinuousLinearMap_apply :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    {f : H₁ → H₂} (hf : IsBoundedLinearMap 𝕜 f) (x : H₁),
    IsBoundedLinearMap.toContinuousLinearMap f hf x = f x)

/- Bundling the unbundled bounded-linearity witness of `K` recovers `K`. -/
#check (@_root_.ContinuousLinearMap.toContinuousLinearMap_isBoundedLinearMap :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [SeminormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] (K : H₁ →L[𝕜] H₂),
    IsBoundedLinearMap.toContinuousLinearMap K K.isBoundedLinearMap = K)
