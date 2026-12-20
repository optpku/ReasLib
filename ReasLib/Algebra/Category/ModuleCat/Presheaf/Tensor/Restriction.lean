/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and restriction of scalars for module presheaves

Restriction of scalars is lax monoidal sectionwise.  This file assembles the sectionwise tensor
comparisons into a reusable morphism of module presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

noncomputable section

universe u v w

namespace PresheafOfModules.Restriction

variable {C : Type u} [Category.{v} C]
variable {O O' : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- Restriction of scalars along a morphism of commutative-ring presheaves. -/
noncomputable abbrev functor (b : O ⟶ O') :
    PresheafOfModules (ringPresheaf O') ⥤ PresheafOfModules (ringPresheaf O) :=
  PresheafOfModules.restrictScalars (PresheafOfModules.presheafStructureMap b)

variable (b : O ⟶ O')
variable (F G : PresheafOfModules (ringPresheaf O'))

/-- The sectionwise unit comparison for restriction of scalars. -/
noncomputable def unitComparisonApp (X : Cᵒᵖ) :
    (𝟙_ (PresheafOfModules (ringPresheaf O))).obj X ⟶
      ((functor b).obj (𝟙_ (PresheafOfModules (ringPresheaf O')))).obj X :=
  ε (ModuleCat.restrictScalars (b.app X).hom)

/-- The sectionwise lax-monoidal comparison for restriction of scalars. -/
noncomputable def tensorComparisonApp (X : Cᵒᵖ) :
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O)
      ((PresheafOfModules.restrictScalars
        (PresheafOfModules.presheafStructureMap b)).obj F)
      ((PresheafOfModules.restrictScalars
        (PresheafOfModules.presheafStructureMap b)).obj G)).obj X ⟶
      ((PresheafOfModules.restrictScalars
        (PresheafOfModules.presheafStructureMap b)).obj
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := O') F G)).obj X :=
  μ (ModuleCat.restrictScalars (b.app X).hom) (F.obj X) (G.obj X)

end PresheafOfModules.Restriction
