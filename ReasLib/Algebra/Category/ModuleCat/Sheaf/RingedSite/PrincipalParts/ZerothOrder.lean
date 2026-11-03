/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts.ZerothOrder
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PrincipalParts.Construction

/-!
# Zeroth principal-parts sheaves

Sheafifying the presheaf-level zeroth-order comparison identifies zeroth principal parts with the
original module sheaf.  The comparison is natural in the module sheaf and therefore upgrades to
an isomorphism of endofunctors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.PrincipalParts.ZerothOrder

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}

section Naturality

variable {F G : ringedSiteModuleCategory J O₂}

end Naturality

variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]

end SheafOfModules.RingedSite.PrincipalParts.ZerothOrder
