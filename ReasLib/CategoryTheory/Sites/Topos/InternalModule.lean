/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Module.Internal.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.InternalRing
public import Mathlib.Algebra.Homology.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse and direct image of module sheaves along a morphism of topoi

The inverse image of a morphism of topoi preserves finite products, so it carries internal
modules to internal modules over the inverse-image internal ring.  The reconstruction
comparison for internal rings then transports these modules to modules over the canonical
ring-valued inverse image.  This gives a presentation-independent inverse-image functor on
sheaves of modules.  Applying the finite-product-preserving right adjoint gives the symmetric
direct-image construction over the canonical ring-valued direct image.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ w

namespace CategoryTheory.Sheaf.InternalModule

variable {C : Type u₀} [Category.{v₀} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget RingCat.{w})]

end CategoryTheory.Sheaf.InternalModule

namespace CategoryTheory.MorphismOfTopoiIn

open Sheaf.InternalModule Sheaf.InternalRing

variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}

variable [J₀.HasSheafCompose (forget RingCat.{w})]
variable [J₁.HasSheafCompose (forget RingCat.{w})]

end CategoryTheory.MorphismOfTopoiIn
