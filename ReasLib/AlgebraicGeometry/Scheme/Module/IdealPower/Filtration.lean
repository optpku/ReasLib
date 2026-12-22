/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Homology

/-!
# Ideal-power filtrations of complexes of scheme modules

This module packages the powers of quasi-coherent ideal-sheaf data as a functorial
decreasing filtration and applies it degreewise to cochain complexes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace IdealPowerFiltration

open CategoryTheory.MonoidalCategory in
private theorem idealPowerAction_naturality
    {C : Type*} [Category C] [MonoidalCategory C] {U T A B : C}
    (j : T ⟶ U) (e : U ≅ 𝟙_ C) (t : A ⟶ B) :
    T ◁ t ≫ j ▷ B ≫ e.hom ▷ B ≫ (λ_ B).hom =
      (j ▷ A ≫ e.hom ▷ A ≫ (λ_ A).hom) ≫ t := by
  simp only [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]

end IdealPowerFiltration

namespace IdealPowerComplex

end IdealPowerComplex

end AlgebraicGeometry.Scheme.Modules
