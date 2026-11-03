/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRing.Sheaf.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.AlgebraExtension.Presentation
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.ExtMap

/-! # Algebra pullback of square-zero extensions -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf.CommRing
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.NaiveCotangent
open scoped DerivedExt SheafOfModules.RingedSite CategoryTheory.Sheaf.FreeAlgebra

noncomputable section
set_option backward.privateInPublic true

universe u

namespace SheafOfModules.RingedSite.FirstOrderThickening.Solution

-- Local instance justification (defeq pin): the presentation comparison and module localization must use the same standard derived category.

-- Local instance justification (defeq pin): the unbundled module category must select the same localization dictionary as the ringed-site category.

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {A B E : Sheaf J CommRingCat.{u}} {f : A ⟶ B} {g : B ⟶ E}
variable {G : SheafOfModules (ringSheaf J E)}

namespace Pullback

end Pullback

namespace Pullback

end Pullback

end SheafOfModules.RingedSite.FirstOrderThickening.Solution
