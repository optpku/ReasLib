/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Extension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.CategoryTheory.Sites.LocallySurjective

/-!
# Pushouts of mixed-scalar extensions

A compatible change of square-zero presentation and kernel coefficients equips the additive
pushout of an extension with the target scalar action and the prescribed infinitesimal map.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Presheaf CategoryTheory.Presieve Opposite
open SheafOfModules.RingedSite
open scoped SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening.Extension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 𝒪1 𝒪2 : Sheaf J CommRingCat.{max u v}}
variable {π1 : 𝒪1 ⟶ 𝒪} {π2 : 𝒪2 ⟶ 𝒪}
variable [Sheaf.IsLocallySurjective π1] [Sheaf.IsLocallySurjective π2]
variable {hπ1 : KernelIdeal.IsSquareZero π1} {hπ2 : KernelIdeal.IsSquareZero π2}
variable {K1 K2 : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}
variable (E₂ : Extension π2)

variable (h : 𝒪2 ⟶ 𝒪1)

/-- The underlying additive inclusion of a mixed-scalar extension. -/
@[expose] noncomputable def inclUnderlying :
    (SheafOfModules.toSheaf (ringSheaf J 𝒪)).obj E₂.kernel ⟶
      (SheafOfModules.toSheaf (ringSheaf J 𝒪2)).obj E₂.middle :=
  (SheafOfModules.toSheaf (ringSheaf J 𝒪2)).map E₂.ι

/-- The underlying abelian map of k : 𝒦₂ ⟶ 𝒦₁. -/
@[expose] noncomputable def kernelUnderlying (k : K2 ⟶ K1) :
    (SheafOfModules.toSheaf (ringSheaf J 𝒪)).obj K2 ⟶
      (SheafOfModules.toSheaf (ringSheaf J 𝒪)).obj K1 :=
  (SheafOfModules.toSheaf (ringSheaf J 𝒪)).map k

/-- The additive pushout of an extension inclusion along a map of kernel coefficients. -/
@[expose] noncomputable def pushoutUnderlying (k : E₂.kernel ⟶ K1) :
    Sheaf J AddCommGrpCat.{max u v} :=
  Limits.pushout (inclUnderlying E₂) (kernelUnderlying k)

/-- The comparison ℱ'₂ ⟶ ℱ'₁ of middle terms is the underlying pushout inclusion. -/
@[expose] noncomputable def pushoutInlSheaf (k : E₂.kernel ⟶ K1) :
    (SheafOfModules.toSheaf (ringSheaf J 𝒪2)).obj E₂.middle ⟶ pushoutUnderlying E₂ k :=
  Limits.pushout.inl (inclUnderlying E₂) (kernelUnderlying k)

/-- The 𝒦₁-leg of the abelian pushout. -/
@[expose] noncomputable def pushoutInrSheaf (k : E₂.kernel ⟶ K1) :
    (SheafOfModules.toSheaf (ringSheaf J 𝒪)).obj K1 ⟶ pushoutUnderlying E₂ k :=
  Limits.pushout.inr (inclUnderlying E₂) (kernelUnderlying k)

/-- The kernel-ideal section of a - h(b) for a compatible lift with π₁(a) = π₂(b). -/
private noncomputable def idealSectionOfDifference (h_comm : h ≫ π1 = π2) (U : Cᵒᵖ)
    (a : 𝒪1.obj.obj U) (b : 𝒪2.obj.obj U)
    (hb : (π2.hom.app U).hom b = (π1.hom.app U).hom a) :
    (KernelIdeal.sheaf π1).val.obj U :=
  (KernelIdeal.sectionsIso π1 U).inv
    ⟨a - (h.hom.app U).hom b, by
      change (π1.hom.app U).hom (a - (h.hom.app U).hom b) = 0
      have hU : (π1.hom.app U).hom ((h.hom.app U).hom b) = (π2.hom.app U).hom b :=
        congrArg (fun f : 𝒪2 ⟶ 𝒪 ↦ (f.hom.app U).hom b) h_comm
      rw [map_sub, hU, hb, sub_self]⟩

/-- 𝒪'₁ acts on 𝒦₁ through π₁. -/
noncomputable def actionOnKernel (h_comm : h ≫ π1 = π2) (k : E₂.kernel ⟶ K1)
    (U : Cᵒᵖ)
    (a : 𝒪1.obj.obj U) (x : K1.val.obj U) :
    (pushoutUnderlying E₂ k).obj.obj U :=
  let aO : (forget₂ CommRingCat.{max u v} RingCat.{max u v}).obj (𝒪.obj.obj U) :=
    (π1.hom.app U).hom a
  let xAct := CategoryTheory.ConcreteCategory.hom ((K1.val.obj U).smul aO) x
  ((InducedCategory.Hom.hom (pushoutInrSheaf E₂ k)).app U) xAct

/-- Type-valued underlying presheaf of the abelian pushout. -/
noncomputable abbrev pushoutUnderlyingType (k : E₂.kernel ⟶ K1) : Cᵒᵖ ⥤ Type (max u v) :=
  (pushoutUnderlying E₂ k).obj ⋙ CategoryTheory.forget AddCommGrpCat.{max u v}

variable (h_comm : h ≫ π1 = π2) (k : E₂.kernel ⟶ K1)

/-- The canonical additive legs form a pushout square. -/
theorem pushout_isPushout :
    IsPushout (inclUnderlying E₂) (kernelUnderlying k)
      (pushoutInlSheaf E₂ k) (pushoutInrSheaf E₂ k) :=
  IsPushout.of_hasPushout (inclUnderlying E₂) (kernelUnderlying k)

end SheafOfModules.RingedSite.FirstOrderThickening.Extension
