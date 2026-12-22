/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.CategoryTheory.GradedObject.Total.Monoidal

/-!
# Total maps of graded algebra sheaves

This file promotes a morphism of naturally graded commutative algebra sheaves to a morphism
of their total algebra sheaves.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.GradedAlgebraSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})
variable {A B : GradedAlgebraSheaf O ℕ} [A.IsCommutative] [B.IsCommutative]

/-- The underlying module map on total objects induced by a morphism of naturally graded
algebra sheaves. -/
noncomputable def totalMapLinear (f : Hom A B) :
    (CategoryTheory.GradedObject.Total.functor
        (I := ℕ) (C := ringedSiteModuleCategory J O)).obj A.toGradedObject ⟶
      (CategoryTheory.GradedObject.Total.functor
        (I := ℕ) (C := ringedSiteModuleCategory J O)).obj B.toGradedObject :=
  (CategoryTheory.GradedObject.Total.functor
    (I := ℕ) (C := ringedSiteModuleCategory J O)).map f.hom

end SheafOfModules.RingedSite.GradedAlgebraSheaf
