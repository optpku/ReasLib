/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction.Composition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening

/-!
# Split module extensions over first-order thickenings

For a first-order thickening `π : 𝒪' ⟶ 𝒪` with a section `σ`,
`restrictEndpointIso` identifies an `𝒪`-module with the result of restricting
scalars along `π` and then along `σ`.

The split extension of `F` by `K` uses the biproduct of their restrictions along
`π`. The module provides this biproduct, the inclusion of the restricted `K`,
and the projection to the restricted `F`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.FirstOrderThickening

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}}

/-- Restriction of scalars along a trivialization followed by restriction along π recovers the
original 𝒪-module, via σ ≫ π = 𝟙 𝒪. -/
noncomputable def restrictEndpointIso (π : 𝒪' ⟶ 𝒪) [IsFirstOrderThickening π]
    (σ : 𝒪 ⟶ 𝒪') (hσ : IsTrivialization σ π)
    (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    (restrictionAlong σ).obj ((restrictionAlong π).obj M) ≅ M :=
  (restrictionAlongCompIso σ π).symm.app M ≪≫
    (eqToIso (congrArg (fun t ↦ (restrictionAlong t).obj M) hσ)) ≪≫
    (SheafOfModules.Restriction.idComponentIso'
      (ringSheafMap (𝟙 𝒪))
      ((sheafCompose J
          (forget₂ CommRingCat.{max u v} RingCat.{max u v})).map_id 𝒪)
      M).symm

namespace ModuleExtension

/-- The restricted biproduct 𝒦 ⊞ ℱ, as an undeformed 𝒪'-module via π.  Source notation
ℱ ⊕ 𝒦 is this split-extension order 0 ⟶ 𝒦 ⟶ ℱ' ⟶ ℱ ⟶ 0. -/
noncomputable abbrev biprodRestrict (π : 𝒪' ⟶ 𝒪)
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪' :=
  (restrictionAlong π).obj K ⊞ (restrictionAlong π).obj F

/-- The left inclusion of the restricted biproduct. -/
noncomputable abbrev biprodInl (π : 𝒪' ⟶ 𝒪)
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    (restrictionAlong π).obj K ⟶ biprodRestrict π F K :=
  biprod.inl

/-- The right projection of the restricted biproduct. -/
noncomputable abbrev biprodSnd (π : 𝒪' ⟶ 𝒪)
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    biprodRestrict π F K ⟶ (restrictionAlong π).obj F :=
  biprod.snd

end ModuleExtension

end SheafOfModules.RingedSite.FirstOrderThickening
