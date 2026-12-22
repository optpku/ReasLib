/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite

/-!
# Composition of change of scalars for sheaves of modules

For morphisms of sheaves of commutative rings on a fixed site, restriction of
scalars along a composite is naturally isomorphic to successive restriction
in reverse order. When the restriction functors admit left adjoints, uniqueness
of left adjoints gives the corresponding isomorphism for successive extension
of scalars in forward order. In particular, extending along a section and then
along its retraction gives a functor naturally isomorphic to the identity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.ChangeOfRings
open SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]

/-- Restriction of scalars along a composite morphism of commutative ring sheaves is
the composite of the corresponding restriction functors. -/
noncomputable def restrictionAlongCompIso {𝒪₁ 𝒪₂ 𝒪₃ : Sheaf J CommRingCat.{max u v}}
    (α : 𝒪₁ ⟶ 𝒪₂) (β : 𝒪₂ ⟶ 𝒪₃) :
    restrictionAlong (α ≫ β) ≅ restrictionAlong β ⋙ restrictionAlong α :=
  eqToIso (congrArg (fun t ↦ SheafOfModules.restrictScalars.{max u v} t)
      ((sheafCompose J (forget₂ CommRingCat.{max u v} RingCat.{max u v})).map_comp α β)) ≪≫
    (SheafOfModules.Restriction.compIso (Sheaf.ringSheafOfCommMap α) (Sheaf.ringSheafOfCommMap β)).symm

/-- Extension of scalars along composable maps of commutative ring sheaves is canonically
isomorphic to extension of scalars along a morphism identified with the composite. -/
noncomputable def extendScalarsCompIsoOfEq {O1 O2 O3 : Sheaf J CommRingCat.{max u v}}
    (α : O1 ⟶ O2) (β : O2 ⟶ O3) (γ : O1 ⟶ O3) (hγ : α ≫ β = γ)
    [(restrictScalars (Sheaf.ringSheafOfCommMap α)).IsRightAdjoint]
    [(restrictScalars (Sheaf.ringSheafOfCommMap β)).IsRightAdjoint]
    [(restrictScalars (Sheaf.ringSheafOfCommMap γ)).IsRightAdjoint] :
    extendScalars (Sheaf.ringSheafOfCommMap α) ⋙ extendScalars (Sheaf.ringSheafOfCommMap β) ≅
      extendScalars (Sheaf.ringSheafOfCommMap γ) :=
  Adjunction.leftAdjointUniq
    (((extendRestrictAdjunction (Sheaf.ringSheafOfCommMap α)).comp
        (extendRestrictAdjunction (Sheaf.ringSheafOfCommMap β))).ofNatIsoRight
      ((restrictionAlongCompIso α β).symm ≪≫
        eqToIso (congrArg (fun t ↦ restrictionAlong t) hγ)))
    (extendRestrictAdjunction (Sheaf.ringSheafOfCommMap γ))

/-- Extension of scalars along a section of a ring-sheaf morphism, followed by extension along
that morphism, is isomorphic to the identity functor. -/
noncomputable def extendScalarsSectionIso {O' O : Sheaf J CommRingCat.{max u v}}
    (σ : O ⟶ O') (π : O' ⟶ O) (hσ : σ ≫ π = 𝟙 O)
    [(restrictScalars (Sheaf.ringSheafOfCommMap σ)).IsRightAdjoint]
    [(restrictScalars (Sheaf.ringSheafOfCommMap π)).IsRightAdjoint] :
    extendScalars (Sheaf.ringSheafOfCommMap σ) ⋙ extendScalars (Sheaf.ringSheafOfCommMap π) ≅
      𝟭 (ringedSiteModuleCategory.{u, v, max u v, max u v} J O) :=
  Adjunction.leftAdjointUniq
    (((extendRestrictAdjunction (Sheaf.ringSheafOfCommMap σ)).comp
        (extendRestrictAdjunction (Sheaf.ringSheafOfCommMap π))).ofNatIsoRight
      ((restrictionAlongCompIso σ π).symm ≪≫
        eqToIso (congrArg (fun t ↦ restrictionAlong t) hσ) ≪≫
          (SheafOfModules.Restriction.idIso' (Sheaf.ringSheafOfCommMap (𝟙 O))
            ((sheafCompose J
                (forget₂ CommRingCat.{max u v} RingCat.{max u v})).map_id O)).symm))
    Adjunction.id

end SheafOfModules.RingedSite.FirstOrderThickening
