/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.CategoryTheory.Fibered.Presheaf.Sheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.SmallEtale
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Quasi-coherent modules and small-étale comparison morphisms

A module presheaf on a category fibred in groupoids is quasi-coherent exactly
when it is locally quasi-coherent and its small-étale comparisons are invertible.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

universe uC vC uR uM

/-- Abstract the scalar restriction before instantiating the large structure
presheaves, so kernel checking does not expand their construction repeatedly. -/
def restrictPresheafToSheaf
    {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{uR}} {R' : Sheaf J RingCat.{uR}}
    (α : R'.obj ⟶ R) (F : PresheafOfModules.{uM} R)
    (hF : Presheaf.IsSheaf J F.presheaf) : SheafOfModules.{uM} R' where
  val := (PresheafOfModules.restrictScalars α).obj F
  isSheaf := hF

end AlgebraicGeometry.GroupoidsOver
