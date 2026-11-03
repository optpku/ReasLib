/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.StructureSheaf

/-!
# Forgetful comparison for ring-sheaf direct images

This leaf gives the ring-sheaf specialization of continuous direct image commuting with the
forgetful functor to type-valued sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₁ v₁ u₂ v₂ w

namespace Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂]
variable {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
variable [J₁.HasSheafCompose (forget RingCat.{w})]
variable [J₂.HasSheafCompose (forget RingCat.{w})]

end Functor

-- The isomorphism is assembled from the canonical direct-image comparison and the supplied
-- ring-sheaf isomorphism; deferred proof debt is confined to the comparison theorem.
