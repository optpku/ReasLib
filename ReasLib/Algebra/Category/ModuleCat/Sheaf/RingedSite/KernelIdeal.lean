/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel ideals on ringed sites

This file exposes the kernel of a same-site morphism of commutative ring sheaves at the three
levels used downstream: as a categorical subobject, as its sheaf of modules, and as the ordinary
ideal `RingHom.ker` on every object of the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O₂ A : Sheaf J CommRingCat.{w}} (π : A ⟶ O₂)

namespace KernelIdeal

/-- The `A`-linear map whose categorical kernel is the kernel ideal of `π`. -/
abbrev map (π : A ⟶ O₂) :
    SheafOfModules.unit (Sheaf.ringSheafOfComm A) ⟶
      (SheafOfModules.pushforward (ringedSiteStructureMap π)).obj
        (SheafOfModules.unit (Sheaf.ringSheafOfComm O₂)) :=
  SheafOfModules.unitToPushforwardObjUnit (ringedSiteStructureMap π)

/-- The kernel ideal of `π` as a subobject of the unit `A`-module sheaf. -/
@[stacks 04BP "kernel ideal in Lemma 18.33.9"]
abbrev subobject (π : A ⟶ O₂) : Subobject (unitModule J A) :=
  kernelSubobject (map π)

/-- The sheaf of `A`-modules underlying the kernel ideal subobject. -/
abbrev sheaf (π : A ⟶ O₂) : SheafOfModules (Sheaf.ringSheafOfComm A) :=
  subobject π

/-- The canonical inclusion of the kernel ideal into the unit `A`-module sheaf. -/
abbrev ι (π : A ⟶ O₂) : sheaf π ⟶ unitModule J A :=
  (subobject π).arrow

section Underlying

variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]

/-- The underlying additive sheaf of the kernel ideal is the categorical kernel of the
underlying additive map. -/
@[stacks 01UP "underlying additive kernel ideal",
  stacks 04BP "underlying additive kernel ideal"]
noncomputable def underlyingKernelIso (π : A ⟶ O₂) :
    (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).obj (sheaf π) ≅
      kernel ((SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).map (map π)) :=
  (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).mapIso
      (kernelSubobjectIso (map π)) ≪≫
    PreservesKernel.iso (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)) (map π)

/-- The canonical factorization of an additive-sheaf morphism whose composite with the kernel
ideal map vanishes. -/
@[stacks 01UP "additive lift to a kernel ideal",
  stacks 04BP "additive lift to a kernel ideal"]
noncomputable def additiveLift (π : A ⟶ O₂)
    {G : Sheaf J AddCommGrpCat.{w}}
    (g : G ⟶
      (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).obj (unitModule J A))
    (hg : g ≫ (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).map (map π) = 0) :
    G ⟶ (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).obj (sheaf π) :=
  kernel.lift _ g hg ≫ (underlyingKernelIso π).inv

end Underlying

/-- The ordinary ideal of sections annihilated by `π` on an object of the site. -/
abbrev sectionIdeal (π : A ⟶ O₂) (U : Cᵒᵖ) : Ideal (A.obj.obj U) :=
  RingHom.ker (π.hom.app U).hom

/-- Sections of the categorical kernel ideal identify canonically with the ordinary kernel ideal
of the component ring homomorphism. -/
@[stacks 01UP "kernel-ideal sections equivalence",
  stacks 04BP "kernel-ideal sections equivalence"]
noncomputable def sectionsIso (π : A ⟶ O₂) (U : Cᵒᵖ) :
    (sheaf π).val.obj U ≅ ModuleCat.of (A.obj.obj U) (sectionIdeal π U) :=
  (SheafOfModules.evaluation (Sheaf.ringSheafOfComm A) U).mapIso
      (kernelSubobjectIso (map π)) ≪≫
    PreservesKernel.iso
      (SheafOfModules.evaluation (Sheaf.ringSheafOfComm A) U) (map π) ≪≫
    ModuleCat.kernelIsoKer
      ((SheafOfModules.evaluation (Sheaf.ringSheafOfComm A) U).map (map π))

/-- The value of the kernel-ideal inclusion on a section over `U`. -/
abbrev ιApp (π : A ⟶ O₂) (U : Cᵒᵖ) (x : (sheaf π).val.obj U) : A.obj.obj U :=
  (ι π).val.app U x

end KernelIdeal

end SheafOfModules.RingedSite
