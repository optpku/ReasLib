/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.KanExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.AlgebraicGeometry.GroupoidsOver.AffineRingedSite

/-!
# Affine comparison of associated ringed topoi

The special cocontinuous inclusion `𝒳_affine,τ ⟶ 𝒳_τ` induces a morphism of
ringed topoi `(Sh(𝒳_affine,τ), 𝒪) ⟶ (Sh(𝒳_τ), 𝒪_𝒳)`, where `𝒪` is the
restriction of the universe-lifted structure sheaf.  The ring-valued inverse
image differs from this restriction by the canonical
`CocontinuousPullback.comparison`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable (X : GroupoidsOver S) (τ : StandardTopology)

variable [∀ P : (Affine X)ᵒᵖ ⥤ Type (u + 1),
    (affineInclusion X).op.HasPointwiseRightKanExtension P]

variable [(X.associatedTopology τ).HasSheafCompose (forget RingCat.{u + 1})]

end AlgebraicGeometry.GroupoidsOver
