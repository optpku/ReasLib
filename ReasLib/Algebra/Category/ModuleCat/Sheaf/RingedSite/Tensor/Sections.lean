/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationMonoidal
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Internal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pure tensor sections on a ringed site

The tensor product of module sheaves is a sheafification rather than an objectwise tensor
product.  This file owns the canonical map from two local sections to a local section of the
tensor product, obtained from the sheafification unit and its monoidal comparison.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (𝒪 : Sheaf J CommRingCat.{w})

variable [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

end SheafOfModules.RingedSite

