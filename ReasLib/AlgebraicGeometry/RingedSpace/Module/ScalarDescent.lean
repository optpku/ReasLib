/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.KernelAnnihilation
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Scalar descent along thickenings

A module annihilated by the kernel of a thickening's structure map admits scalar descent
by locally lifting scalars and gluing their actions on the underlying additive sheaf.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ScalarDescent

variable {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsThickening i]
variable (M : X'.Modules)
variable (hM : SheafOfModules.IsAnnihilatedByKernel (toRingCatSheafHom i) M)

private def localActionFamily (U : Opens X')
    (r : X.presheaf.obj (op ((Opens.map i.hom.base).obj U))) (m : M.val.obj (op U)) :
    (Presheaf.imageSieve i.hom.c r).arrows.FamilyOfElements
      (M.val.presheaf ⋙ forget AddCommGrpCat) :=
  fun V inclusion member =>
    @SMul.smul (X'.ringCatSheaf.obj.obj (op V)) (M.val.obj (op V)) inferInstance
      (Presheaf.localPreimage i.hom.c r inclusion member)
      (M.val.map inclusion.op m)

include hM in
private theorem localAction_compatible (U : Opens X')
    (r : X.presheaf.obj (op ((Opens.map i.hom.base).obj U))) (m : M.val.obj (op U)) :
    (localActionFamily i M U r m).Compatible := by
  intro V₁ V₂ W restriction₁ restriction₂ inclusion₁ inclusion₂ member₁ member₂ square
  change M.val.map restriction₁.op
      (@SMul.smul (X'.ringCatSheaf.obj.obj (op V₁)) (M.val.obj (op V₁)) inferInstance
        (Presheaf.localPreimage i.hom.c r inclusion₁ member₁) (M.val.map inclusion₁.op m)) =
    M.val.map restriction₂.op
      (@SMul.smul (X'.ringCatSheaf.obj.obj (op V₂)) (M.val.obj (op V₂)) inferInstance
        (Presheaf.localPreimage i.hom.c r inclusion₂ member₂) (M.val.map inclusion₂.op m))
  erw [M.val.map_smul, M.val.map_smul,
    ← M.val.map_comp_apply, ← M.val.map_comp_apply]
  simp only [← op_comp]
  apply eq_of_sub_eq_zero
  erw [← sub_smul]
  apply hM
  change i.hom.c.app (op W)
    (X'.presheaf.map restriction₁.op (Presheaf.localPreimage i.hom.c r inclusion₁ member₁) -
      X'.presheaf.map restriction₂.op (Presheaf.localPreimage i.hom.c r inclusion₂ member₂)) = 0
  rw [map_sub, NatTrans.naturality_apply, NatTrans.naturality_apply,
    Presheaf.app_localPreimage, Presheaf.app_localPreimage]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, square, sub_self]

/-- The action of a reduced scalar on a section is obtained by gluing the actions of its
local lifts. -/
def act (U : Opens X')
    (r : X.presheaf.obj (op ((Opens.map i.hom.base).obj U))) (m : M.val.obj (op U)) :
    M.val.obj (op U) :=
  (Presheaf.IsSheaf.isSheafFor
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat) M.isSheaf)
    (Presheaf.imageSieve i.hom.c r)
    ((IsThickening.c_locallySurjective (i := i)).imageSieve_mem r)).amalgamate
      (localActionFamily i M U r m) (localAction_compatible i M hM U r m)

/-- On any open where a chosen local lift exists, the descended action equals the original
action of that lift. -/
theorem act_local (U : Opens X')
    (r : X.presheaf.obj (op ((Opens.map i.hom.base).obj U))) (m : M.val.obj (op U))
    {V : Opens X'} (inclusion : V ⟶ U) (member : Presheaf.imageSieve i.hom.c r inclusion) :
    M.val.map inclusion.op (act i M hM U r m) =
      @SMul.smul (X'.ringCatSheaf.obj.obj (op V)) (M.val.obj (op V)) inferInstance
        (Presheaf.localPreimage i.hom.c r inclusion member) (M.val.map inclusion.op m) := by
  exact Presieve.IsSheafFor.valid_glue _ (localAction_compatible i M hM U r m)
    inclusion member

private def baseIso : X.carrier ≅ X'.carrier :=
  @asIso _ _ _ _ i.hom.base (IsThickening.base_isIso (i := i))

private def additiveSheaf : TopCat.Sheaf AddCommGrpCat X.carrier :=
  (TopCat.Sheaf.pushforward AddCommGrpCat (baseIso i).inv).obj
    ((SheafOfModules.toSheaf X'.ringCatSheaf).obj M)

end AlgebraicGeometry.RingedSpace.Hom.ScalarDescent
