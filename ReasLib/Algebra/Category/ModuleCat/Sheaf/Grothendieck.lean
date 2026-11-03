/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckLarge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckUniverse
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v r w

namespace SheafOfModules

/-- Sheaves of modules over a ring sheaf admit a separator. -/
instance hasSeparator
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (𝒪 : Sheaf J RingCat.{max u v}) :
    HasSeparator (SheafOfModules.{max u v} 𝒪) :=
  ⟨LargeSite.generator J 𝒪, LargeSite.generator_isSeparator J 𝒪⟩

/-- Sheaves of modules over a ring sheaf form a Grothendieck abelian category. -/
@[stacks 0142, stacks 01DU "Grothendieck-abelian owner"]
instance isGrothendieckAbelian
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (𝒪 : Sheaf J RingCat.{max u v}) :
    IsGrothendieckAbelian.{max u v} (SheafOfModules.{max u v} 𝒪) :=
  LargeSite.grothendieck J 𝒪

end SheafOfModules
