/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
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
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Grothendieck abelian category of sheaves of modules

Let `C` be a category with objects in universe `u` and morphisms in universe `v`,
and let `O` be a sheaf of rings for a Grothendieck topology on `C`. This module
provides a separator for sheaves of `O`-modules in universe `max u v`, assuming
weak sheafification for abelian groups and that its equivalences are the locally
bijective morphisms. With sheafification, the category of sheaves of
`O`-modules is Grothendieck abelian. In particular, it has exact filtered
colimits in that universe.

The Stacks Project discusses enough injectives and functorial injective
embeddings for this category in
[Modules on a ringed site](https://stacks.math.columbia.edu/tag/01DU) and their
use for derived categories in
[Functorial injective embeddings and resolution functors](https://stacks.math.columbia.edu/tag/0142).
-/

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
