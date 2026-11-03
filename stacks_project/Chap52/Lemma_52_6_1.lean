/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PrincipalInternalHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.RingedSiteDerived
open SheafOfModules.RingedSite.ExtendedCech
open RingedSite.Hom.ModuleDerived

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {O : Sheaf J CommRingCat.{u}}

/- Lemma 52.6.1 (1): for localized derived objects, ambient sheaf-valued derived
internal Hom agrees with localized derived internal Hom after restriction of scalars. -/

/- Lemma 52.6.1 (1) in particular: the ambient derived internal-Hom model of two
localized objects has identical source and target localized scalar actions. -/

/- Lemma 52.6.1 (2): ambient derived internal Hom from a localized object is
localized derived internal Hom into coextension, restricted to the original structure sheaf. -/

/- Restricted coextension is the ambient derived internal Hom from the principal
localization of the structure sheaf. -/

/- Lemma 52.6.1 (2) in particular: derived internal Hom from the principal
localization is idempotent. -/

/- Lemma 52.6.1 (3): iterated derived internal Hom with outer parameter f and inner
parameter g agrees with derived internal Hom from the localization at gf. -/

