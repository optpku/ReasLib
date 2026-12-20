/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Continuous linear maps with finite-dimensional range

A continuous linear map from an infinite-dimensional space over a division
ring has a nontrivial kernel if its range is finite-dimensional. Indeed, an
injective map would embed the domain linearly into that finite-dimensional
range, forcing the domain to be finite-dimensional too.
-/

public section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [DivisionRing 𝕜]
variable [TopologicalSpace H₁] [AddCommGroup H₁] [Module 𝕜 H₁]
variable [TopologicalSpace H₂] [AddCommGroup H₂] [Module 𝕜 H₂]

/-- A continuous linear map from an infinite-dimensional vector space over a division ring
with finite-dimensional range is not injective. -/
theorem not_injective_of_finiteDimensional_range
    (K : H₁ →L[𝕜] H₂)
    (hH₁ : ¬ FiniteDimensional 𝕜 H₁)
    (h_range_fin : FiniteDimensional 𝕜 K.range) :
    ¬ Function.Injective K := by
  intro h_inj
  have h_rangeRestrict_inj : Function.Injective K.rangeRestrict.toLinearMap := by
    simpa only [toLinearMap_rangeRestrict] using
      K.toLinearMap.injective_rangeRestrict_iff.2 h_inj
  exact hH₁ (@FiniteDimensional.of_injective _ _ _ _ _ _ _ _
    K.rangeRestrict.toLinearMap h_rangeRestrict_inj h_range_fin)

end ContinuousLinearMap
