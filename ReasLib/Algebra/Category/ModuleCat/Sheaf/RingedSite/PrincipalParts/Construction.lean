/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialOperator
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# The canonical principal-parts sheaf

For a morphism of commutative ring sheaves on a site, this file sheafifies the
sectionwise principal-parts presheaf.  The resulting sheaf is equipped with an explicit
corepresentation of the functor of bounded-order differential operators.

The construction is independent of a topological-space realization of the site.  All scalar
structures depending on the chosen ring-sheaf morphism remain confined to sectionwise data.

@stack 09CT
@stack 0G3S
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.PrincipalParts

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}

section Functoriality

variable {F G H : ringedSiteModuleCategory J O₂}

end Functoriality

namespace Presentation

/-- The target presheaf in the fixed-ring module-sheafification adjunction. -/
abbrev targetPresheaf (G : ringedSiteModuleCategory J O₂) :
    PresheafOfModules (Sheaf.ringSheafOfComm O₂).obj :=
  (moduleSheafificationRightAdjoint O₂).obj G

namespace Section

/-- Sectionwise differential operators of order at most `k`, with the scalar structures induced
by the explicitly chosen ring-sheaf morphism `phi` kept behind a single API boundary. -/
noncomputable abbrev operators
    (phi : O₁ ⟶ O₂) (F : ringedSiteModuleCategory J O₂) (k : ℕ)
    (G : ringedSiteModuleCategory J O₂) (X : Cᵒᵖ) :=
  _root_.PrincipalParts.RingHom.operators
    (phi.hom.app X).hom (F.val.obj X) k (G.val.obj X)

end Section

namespace Section

end Section

end Presentation

end SheafOfModules.RingedSite.PrincipalParts

namespace SheafOfModules.RingedSite.DifferentialOperators

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}

end SheafOfModules.RingedSite.DifferentialOperators
