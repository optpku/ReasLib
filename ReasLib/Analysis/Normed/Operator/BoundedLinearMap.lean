/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Bundling bounded linear maps

Turning a function with an `IsBoundedLinearMap` witness into a
`ContinuousLinearMap` preserves its values. Bundling the underlying function
of an existing continuous linear map with its bounded-linearity witness
recovers that map.
-/

public section

universe u v w

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
variable [SeminormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]

namespace IsBoundedLinearMap

/-- Evaluating the bundled operator associated to `hf` recovers the original map. -/
@[simp] theorem toContinuousLinearMap_apply {f : H₁ → H₂} (hf : IsBoundedLinearMap 𝕜 f)
    (x : H₁) :
    IsBoundedLinearMap.toContinuousLinearMap f hf x = f x :=
  rfl

end IsBoundedLinearMap

namespace ContinuousLinearMap

/-- Bundling the unbundled bounded-linearity witness of `K` recovers `K`. -/
@[simp] theorem toContinuousLinearMap_isBoundedLinearMap (K : H₁ →L[𝕜] H₂) :
    IsBoundedLinearMap.toContinuousLinearMap K K.isBoundedLinearMap = K := by
  ext x
  rfl

end ContinuousLinearMap
