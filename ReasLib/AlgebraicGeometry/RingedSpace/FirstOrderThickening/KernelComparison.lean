/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ScalarDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module

/-!
# Kernel comparisons for first-order thickenings

Inverse-image kernels and the pullback of the kernel ideal identify by transporting kernel
sections along the underlying homeomorphism. The inverse to the kernel adjunction unit is
specified by scalar descent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening

/-- A first-order thickening induces an isomorphism of underlying topological spaces. -/
def thickeningBaseIso {X X' : RingedSpace.{u}} (h : X ⟶ X') [IsFirstOrderThickening h] :
    X.carrier ≅ X'.carrier :=
  @asIso TopCat.{u} _ X.carrier X'.carrier h.hom.base (instIsIso_base (i := h))

section Comparison

variable {X X' : RingedSpace.{u}} (h : X ⟶ X') [IsFirstOrderThickening h]

private def homeoPullbackIso :
    (TopCat.Sheaf.pullback CommRingCat.{u} h.hom.base).obj X'.sheaf ≅
      (TopCat.Sheaf.pushforward CommRingCat.{u} (thickeningBaseIso h).inv).obj X'.sheaf :=
  (TopCat.Sheaf.pullbackIso CommRingCat.{u} h.hom.base).app X'.sheaf ≪≫
    (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u}).mapIso
      ((TopCat.Presheaf.pullbackHomIsoPushforwardInv CommRingCat.{u}
        (thickeningBaseIso h)).app X'.presheaf) ≪≫
    (sheafificationIso (J := Opens.grothendieckTopology X)
      ((TopCat.Sheaf.pushforward CommRingCat.{u} (thickeningBaseIso h).inv).obj X'.sheaf)).symm

private def forwardRaw (U : (Opens X')ᵒᵖ) (x : (kernelIdealSheaf h).val.obj U) :
    ((TopCat.Sheaf.pullback CommRingCat.{u} h.hom.base).obj X'.sheaf).obj.obj
      (op ((Opens.map h.hom.base).obj U.unop)) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} h.hom.base).unit.app
    X'.sheaf).hom.app U (KernelIdeal.ιApp (commRingSheafPushforwardMap h) U x)

private abbrev ForwardMembership :=
  ∀ U x, forwardRaw h U x ∈ KernelIdeal.sectionIdeal
    (inverseImageStructureSheafHomComm h) (op ((Opens.map h.hom.base).obj U.unop))

end Comparison

/-- Underlying additive groups of module direct images are sections on inverse-image opens. -/
def pushforwardAppAddIso {X Y : RingedSpace.{u}} (h : X ⟶ Y) (N : X.Modules)
    (U : (Opens Y.carrier)ᵒᵖ) :
    (forget₂ (ModuleCat.{u} (Y.ringCatSheaf.obj.obj U)) AddCommGrpCat.{u}).obj
        (((h _*).obj N).val.obj U) ≅
      (forget₂ (ModuleCat.{u}
          (X.ringCatSheaf.obj.obj (op ((Opens.map h.hom.base).obj (unop U)))))
        AddCommGrpCat.{u}).obj
        (N.val.obj (op ((Opens.map h.hom.base).obj (unop U)))) := Iso.refl _

/-- The underlying additive group of the unit module is the additive structure sheaf. -/
def unitAppAddIso {X : RingedSpace.{u}} (U : (Opens X.carrier)ᵒᵖ) :
    (forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj U)) AddCommGrpCat.{u}).obj
        ((SheafOfModules.unit X.ringCatSheaf).val.obj U) ≅
      (forget₂ RingCat.{u} AddCommGrpCat.{u}).obj
        ((forget₂ CommRingCat.{u} RingCat.{u}).obj (X.presheaf.obj U)) := Iso.refl _

/-- An additive section of a module is its underlying module section. -/
def addToModuleSection {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (x : (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M) : M := x

end AlgebraicGeometry.RingedSpace.Thickening
