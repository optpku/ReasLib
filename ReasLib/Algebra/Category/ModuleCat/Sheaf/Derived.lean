/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The derived category of sheaves of modules

For a sheaf of rings on a Grothendieck site, this file equips the category of
sheaves of modules with its standard unbounded derived category under the stated
sheafification and Grothendieck abelian hypotheses. This derived category is
obtained by inverting quasi-isomorphisms of cochain complexes of module sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The standard unbounded derived category of sheaves of modules over a ring sheaf. -/
noncomputable instance hasDerivedCategory
    (𝒪 : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [IsGrothendieckAbelian.{w} (SheafOfModules.{w} 𝒪)] :
    HasDerivedCategory (SheafOfModules.{w} 𝒪) :=
  HasDerivedCategory.standard _

end SheafOfModules

end
