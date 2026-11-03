/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of same-site extension of scalars

For a morphism of sheaves of commutative rings on a topological space, extension of scalars
commutes with taking stalks.  The public owner is a natural transformation whose components point
from scalar extension of the original stalk to the stalk of the sheaf-level scalar extension.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace TopCat.Sheaf.ChangeOfRings.Stalk

variable {X : TopCat.{u}} {O O' : X.Sheaf CommRingCat.{u}}
variable [(Opens.grothendieckTopology X).HasSheafCompose
  (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism on stalk rings induced by a same-space morphism of commutative-ring sheaves. -/
abbrev ringMap (p : O ⟶ O') (x : X) : O.presheaf.stalk x ⟶ O'.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map p.hom

/-- The explicit pullback construction underlying same-site extension of scalars. -/
noncomputable abbrev construction (p : O ⟶ O')
    (F : SheafOfModules (ringSheafOfComm O)) :
    SheafOfModules (ringSheafOfComm O') :=
  (PresheafOfModules.sheafification (𝟙 (ringSheafOfComm O').obj)).obj
    ((PresheafOfModules.pullback
      (TopCat.Presheaf.commRingPresheafHomOverId p.hom)).obj F.val)

/-- The canonical comparison from the explicit pullback construction to the chosen
extension-of-scalars functor. -/
noncomputable def constructionToExtension (p : O ⟶ O')
    (F : SheafOfModules (ringSheafOfComm O)) :
    construction p F ⟶
      (SheafOfModules.ChangeOfRings.extendScalars (ringSheafMap p)).obj F :=
  (SheafOfModules.pullbackIso (ringedSiteStructureMap p)).inv.app F ≫
    (SheafOfModules.ChangeOfRings.pullbackIso (ringSheafMap p)).hom.app F

/-- The explicit inverse from the chosen extension-of-scalars functor to its pullback
construction. -/
noncomputable def constructionToExtensionInv (p : O ⟶ O')
    (F : SheafOfModules (ringSheafOfComm O)) :
    (SheafOfModules.ChangeOfRings.extendScalars (ringSheafMap p)).obj F ⟶
      construction p F :=
  (SheafOfModules.ChangeOfRings.pullbackIso (ringSheafMap p)).inv.app F ≫
    (SheafOfModules.pullbackIso (ringedSiteStructureMap p)).hom.app F

end TopCat.Sheaf.ChangeOfRings.Stalk
