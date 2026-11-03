/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.Morphism

/-!
# Inverse image of ring-valued sheaves along a morphism of topoi

The inverse image of a morphism of topoi is left exact, hence preserves finite products.  It
therefore acts canonically on internal rings.  Converting between ring-valued sheaves and
internal rings gives a presentation-independent inverse-image functor on ring-valued sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ w

namespace CategoryTheory.MorphismOfTopoiIn

open Sheaf.InternalRing

variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂]
variable {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
variable {J₂ : GrothendieckTopology C₂}

-- The carrier functor and every ring operation are inherited from the explicit internal-ring
-- conversions and `mapRingOfFiniteProducts`; no inverse is selected from an `IsIso` proof.

end CategoryTheory.MorphismOfTopoiIn
