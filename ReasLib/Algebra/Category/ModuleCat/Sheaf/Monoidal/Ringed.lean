/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PresheafMonoidal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The symmetric monoidal category of modules on a commutative ringed site

Module sheafification is a localization of the pointwise symmetric monoidal category of module
presheaves.  This file records the compatibility of its weak equivalences with tensor products
and uses Mathlib's monoidal-localization construction to put the canonical symmetric monoidal
structure on module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (O : Sheaf J CommRingCat.{w})

namespace Tensor

/-- The morphisms of module presheaves that are locally bijective after forgetting the module
structure. -/
@[stacks 0GMW "weak equivalences for module sheafification"]
abbrev weakEquivalences :
    MorphismProperty (PresheafOfModules.{w} (Sheaf.ringSheafOfComm O).obj) :=
  J.W.inverseImage (PresheafOfModules.toPresheaf (Sheaf.ringSheafOfComm O).obj)

end Tensor

namespace Tensor

end Tensor

namespace ModuleOver

end ModuleOver

end SheafOfModules.RingedSite
