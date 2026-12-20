/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Chain rules for scalar-valued gradients

For a scalar outer function, its gradient already incorporates conjugation.
The filter rule therefore transports the gradient as `g' • f'`.
-/

public section
noncomputable section

open InnerProductSpace Set Filter Topology
open scoped Gradient

variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {f : E → 𝕜} {g : 𝕜 → 𝕜} {f' x : E} {g' : 𝕜}
variable {L : Filter E} {L' : Filter 𝕜} {s : Set E} {t : Set 𝕜}

/-- Chain rule along filters for a scalar outer function. -/
theorem HasGradientAtFilter.comp (hg : HasGradientAtFilter g g' (f x) L')
    (hf : HasGradientAtFilter f f' x L) (hL : Tendsto f L L') :
    HasGradientAtFilter (g ∘ f) (g' • f') x L := by
  unfold HasGradientAtFilter at hf ⊢
  rw [map_smulₛₗ]
  exact hg.hasDerivAtFilter.comp_hasFDerivAtFilter hf
    (hL.prodMap (tendsto_pure_pure f x))

/-- Chain rule within sets when the inner function maps one set into the other. -/
theorem HasGradientWithinAt.comp (hg : HasGradientWithinAt g g' t (f x))
    (hf : HasGradientWithinAt f f' s x) (hst : MapsTo f s t) :
    HasGradientWithinAt (g ∘ f) (g' • f') s x :=
  HasGradientAtFilter.comp hg hf (hf.continuousWithinAt.tendsto_nhdsWithin hst)

/-- Chain rule for an outer gradient at a point and an inner gradient within a set. -/
theorem HasGradientAt.comp_hasGradientWithinAt (hg : HasGradientAt g g' (f x))
    (hf : HasGradientWithinAt f f' s x) :
    HasGradientWithinAt (g ∘ f) (g' • f') s x :=
  HasGradientAtFilter.comp hg hf hf.continuousWithinAt

/-- Chain rule at a point for a scalar outer function. -/
theorem HasGradientAt.comp (hg : HasGradientAt g g' (f x)) (hf : HasGradientAt f f' x) :
    HasGradientAt (g ∘ f) (g' • f') x :=
  HasGradientAtFilter.comp hg hf hf.continuousAt

/-- The gradient of the composition with a scalar outer function. -/
theorem gradient_comp (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x) :
    ∇ (g ∘ f) x = ∇ g (f x) • ∇ f x :=
  (hg.hasGradientAt.comp hf.hasGradientAt).gradient

/-- Pull back a gradient along an arbitrary pointwise Fréchet derivative using its adjoint. -/
theorem HasGradientAt.comp_hasFDerivAt
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {H : F → 𝕜} {g : F} {f : E → F} {A : E →L[𝕜] F} {x : E}
    (hH : HasGradientAt H g (f x)) (hf : HasFDerivAt f A x) :
    HasGradientAt (H ∘ f) (A.adjoint g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : toDual 𝕜 E (A.adjoint g) = (toDual 𝕜 F g).comp A := by
    ext z
    simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
  rw [he]
  exact hH.hasFDerivAt.comp x hf
