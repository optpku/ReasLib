/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function

/-!
# Convex functions under linear precomposition

Precomposing an extended-real-valued convex function `g` with a linear map `A`
preserves convexity. The real-height epigraph of `g ∘ A` is the preimage of the
epigraph of `g` under the linear map `(x, t) ↦ (A x, t)`.
-/

@[expose] public section

/-- Precomposing a convex extended-real-valued function with a linear map preserves
convexity. -/
lemma is_convex_function_precompose_linearMap
    {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (A : X →ₗ[ℝ] Y) {g : Y → EReal} (hg : is_convex_function g) :
    is_convex_function (fun x ↦ g (A x)) := by
  let Aprod : X × ℝ →ₗ[ℝ] Y × ℝ :=
    LinearMap.prodMap A (LinearMap.id)
  have hpre :
      realEpigraph (fun x ↦ g (A x)) = Aprod ⁻¹' realEpigraph g := by
    -- The epigraph of the precomposed function is exactly the linear preimage of the old epigraph.
    ext p
    rfl
  -- Apply convexity of epigraphs through the linear map on graph coordinates.
  change Convex ℝ (realEpigraph (fun x ↦ g (A x)))
  rw [hpre]
  exact Convex.linear_preimage (hs := hg) Aprod
