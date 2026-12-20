/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.Module.Internal.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Component maps of internal module morphisms

Let `R` be a sheaf of rings on a site. For two sheaves of `R`-modules,
`CategoryTheory.Sheaf.InternalModule.underlyingApp` evaluates a morphism between
their underlying sheaves of types at an object of the site. The resulting
function is expressed between the carriers of the original section modules, so
their module instances remain available to typeclass inference.
-/

@[expose] public section

open CategoryTheory

universe u₀ v₀ u₁ v₁ w

namespace CategoryTheory.Sheaf.InternalModule

variable {C : Type u₀} [Category.{v₀} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget RingCat.{w})]

/-- The component function with its module carriers retained for instance
inference. Forgetting to a type-valued sheaf erases these bundled instances. -/
noncomputable def underlyingApp (R : Sheaf J RingCat.{w})
    {M N : SheafOfModules.{w} R}
    (α : (ToInternal.underlying R).obj M ⟶ (ToInternal.underlying R).obj N)
    (U : Cᵒᵖ) : M.val.obj U → N.val.obj U := α.hom.app U

end CategoryTheory.Sheaf.InternalModule

namespace CategoryTheory.MorphismOfTopoiIn

variable {C₀ : Type u₀} [Category.{v₀} C₀] {J₀ : GrothendieckTopology C₀}
variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
variable [J₀.HasSheafCompose (forget RingCat.{w})]
variable [J₁.HasSheafCompose (forget RingCat.{w})]
variable (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, w} J₀ J₁)
variable (R : Sheaf J₀ RingCat.{w})

end CategoryTheory.MorphismOfTopoiIn
