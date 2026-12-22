/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialOperator
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PrincipalParts.Construction

/-!
# Principal parts and sheafification

This file compares the two canonical ways to pass sectionwise principal parts to sheaves:
sheafifying the principal-parts presheaf of the original data, and first sheafifying the rings
and module and then taking their principal-parts sheaf.

Both comparison directions are explicit.  The reverse map classifies the universal differential
obtained by sheafifying the sectionwise universal differential, so downstream users can work
with the map and its universal-property API without extracting data from an `IsIso` proof.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.PrincipalParts.Sheafification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

/-- The morphism of commutative-ring sheaves induced by a morphism of commutative-ring
presheaves. -/
abbrev sheafifiedRingMap (phi : O₁ ⟶ O₂) :
    PresheafOfModules.commRingSheafification J O₁ ⟶
      PresheafOfModules.commRingSheafification J O₂ :=
  PresheafOfModules.commRingSheafificationMap J phi

end SheafOfModules.RingedSite.PrincipalParts.Sheafification
