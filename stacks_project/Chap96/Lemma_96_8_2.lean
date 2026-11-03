/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap96.Lemma_96_8_2_Comparison
import StacksCheckRecall

@[expose] public section
open AlgebraicGeometry CategoryTheory FiberedCategoryOver.Groupoids
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {𝒳 𝒴 : GroupoidsOver S} {X Y : Over S}
variable   (f : 𝒳 ⟶ 𝒴) (τ : StandardTopology)

variable [HasSheafify (τ.overTopology X.left) (Type u)]
variable [∀ P : 𝒳.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]

/- Lemma 96.8.2: let `S` be a scheme and let `f : 𝒳 ⟶ 𝒴` be a 1-morphism of
categories fibred in groupoids over `S`. Assume `𝒳` and `𝒴` are representable by
schemes, exhibited by equivalences `eX : 𝒳 ≌ slice X` and `eY : 𝒴 ≌ slice Y`.
Let `Presentation.recover eX eY f` be the corresponding morphism of schemes over
`S`. For each standard topology `τ ∈ {Zariski, étale, smooth, syntomic, fppf}`,
the morphism of ringed topoi `associatedRingedToposHom f τ` agrees with the
morphism of ringed topoi
`StandardTopology.Big.ringedToposHom τ (Presentation.recover eX eY f).left` via
the identifications `associatedRingedSiteToposHom` of Lemma 96.8.1. -/

end AlgebraicGeometry.GroupoidsOver
