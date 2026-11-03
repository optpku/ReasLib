/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.Triangulated
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated
open ComplexShape

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [Preadditive (ringedSiteModuleCategory J 𝒪)]
variable [HasZeroObject (ringedSiteModuleCategory J 𝒪)]
variable [HasBinaryBiproducts (ringedSiteModuleCategory J 𝒪)]
variable [MonoidalCategory (ringedSiteModuleCategory J 𝒪)]
variable [MonoidalPreadditive (ringedSiteModuleCategory J 𝒪)]

/- Lemma 21.17.6 (1): in the homotopy category of modules on a ringed site, K-flatness of the
first two objects of a distinguished triangle implies K-flatness of the third. -/

/- Lemma 21.17.6 (2): in the homotopy category of modules on a ringed site, K-flatness of the
first and third objects of a distinguished triangle implies K-flatness of the second. -/

/- Lemma 21.17.6 (3): in the homotopy category of modules on a ringed site, K-flatness of the
last two objects of a distinguished triangle implies K-flatness of the first. -/

end SheafOfModules.RingedSite
