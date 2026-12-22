/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham.Map
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of ringed-site de Rham complexes

A commutative square of commutative ring sheaves induces a morphism from the
source de Rham complex to the scalar restriction of the target complex.  The
degreewise construction sheafifies the presheaf map and uses the canonical
comparisons between sheafification and restriction of scalars.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DeRham

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ O₁' O₂' : Sheaf J CommRingCat.{max u v}}
variable {a : O₁ ⟶ O₁'} {φ : O₁ ⟶ O₂} {φ' : O₁' ⟶ O₂'} {b : O₂ ⟶ O₂'}

/-- Restriction of cochain complexes of module sheaves along the upper
horizontal map. -/
@[stacks 0FKQ "restriction for ringed-site de Rham complexes"]
abbrev complexRestriction (a : O₁ ⟶ O₁') :=
  (restriction a).mapHomologicalComplex (up ℕ)

namespace Restriction

/-- The canonical comparison from the identity functor to restriction along an identity
commutative-ring-sheaf morphism. -/
@[stacks 0FKQ "identity restriction for ringed-site de Rham maps"]
noncomputable def idIso (O : Sheaf J CommRingCat.{max u v}) :
    (𝟭 (ringedSiteModuleCategory J O) :
        ringedSiteModuleCategory J O ⥤ ringedSiteModuleCategory J O) ≅
      restriction (𝟙 O) :=
  SheafOfModules.Restriction.idIso'
    (Sheaf.ringSheafOfCommMap (𝟙 O))
    ((sheafCompose J (forget₂ CommRingCat RingCat)).map_id O)

/-- The canonical comparison from two successive square restrictions to restriction along
their composite. -/
@[stacks 0FKQ "composition restriction for ringed-site de Rham maps"]
noncomputable def compIso
    {O₁'' : Sheaf J CommRingCat.{max u v}}
    (a : O₁ ⟶ O₁') (a' : O₁' ⟶ O₁'') :
    restriction a' ⋙ restriction a ≅ restriction (a ≫ a') :=
  SheafOfModules.Restriction.compIso'
    (Sheaf.ringSheafOfCommMap a) (Sheaf.ringSheafOfCommMap a') (Sheaf.ringSheafOfCommMap (a ≫ a'))
    ((sheafCompose J (forget₂ CommRingCat RingCat)).map_comp a a')

namespace Complex

/-- The complex-level comparison from the identity functor to restriction along an identity
commutative-ring-sheaf morphism. -/
@[stacks 0FKQ "identity restriction for ringed-site de Rham complexes"]
noncomputable def idIso
    (O : Sheaf J CommRingCat.{max u v}) :
    (𝟭 (CochainComplex (ringedSiteModuleCategory J O) ℕ)) ≅
      complexRestriction (𝟙 O) :=
  (Functor.mapHomologicalComplexIdIso
      (ringedSiteModuleCategory J O) (up ℕ)).symm ≪≫
    NatIso.mapHomologicalComplex (Restriction.idIso O) (up ℕ)

/-- The complex-level comparison from two successive square restrictions to restriction along
their composite. -/
@[stacks 0FKQ "composition restriction for ringed-site de Rham complexes"]
noncomputable def compIso
    {O₁'' : Sheaf J CommRingCat.{max u v}}
    (a : O₁ ⟶ O₁') (a' : O₁' ⟶ O₁'') :
    complexRestriction a' ⋙ complexRestriction a ≅
      complexRestriction (a ≫ a') :=
  Functor.mapHomologicalComplexCompIso (Restriction.compIso a a') (up ℕ)

end Complex

end Restriction

end SheafOfModules.RingedSite.DeRham
