/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.Linear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived.Category
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Global sections over a base ring

This file sets up the context for taking global sections of sheaves of modules
on a site with a structure sheaf of commutative `A`-algebras, where `A` is a
commutative ring. The `A`-algebra structure supplies the base scalars for
viewing global sections as `A`-modules. The setup assumes that forgetting the
algebra structure and then commutativity preserves the sheaf condition, and
that sheafification of abelian-group presheaves is available with its weak
equivalences characterized by locally bijective maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf.CommAlg
open SheafOfModules.RingedSite (unitModule)

noncomputable section

universe u v w

namespace SheafOfModules.CommAlg

variable {A : Type w} [CommRing A]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} A) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O : Sheaf J (CommAlgCat.{w} A))

variable [UnivLE.{u, w}]

variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

end SheafOfModules.CommAlg

