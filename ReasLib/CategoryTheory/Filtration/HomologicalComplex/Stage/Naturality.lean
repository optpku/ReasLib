/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors

/-!
# Natural transformations between filtration-stage functors

The stages of a filtered complex form a diagram indexed by the opposite order on
the integers. The inclusions give a natural transformation to the constant diagram
on the underlying complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe v u w

namespace CategoryTheory.HomologicalComplex.Filtered.Stage

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {ι : Type w} {c : ComplexShape ι}

/-- Stages form a diagram of functors on filtered complexes of any shape. -/
def diagram :
    ℤᵒᵖ ⥤ HomologicalComplex (FilteredObject C ℤᵒᵖ) c ⥤ HomologicalComplex C c where
  obj i := functor i.unop
  map f := comparisonNatTrans (leOfHom f.unop)
  map_id i := by
    apply NatTrans.ext
    funext K
    exact comparison_refl K i.unop
  map_comp {i j k} f g := by
    apply NatTrans.ext
    funext K
    exact (comparison_comp K (leOfHom g.unop) (leOfHom f.unop)).symm

/-- Stage inclusions give a natural transformation to the constant diagram. -/
def inclusions :
    diagram (C := C) (c := c) ⟶ (Functor.const ℤᵒᵖ).obj underlyingFunctor where
  app i := inclusionNatTrans i.unop
  naturality _ _ f := by
    apply NatTrans.ext
    funext K
    exact (comparison_comp_inclusion K (leOfHom f.unop)).trans (Category.comp_id _).symm

@[simp]
lemma diagram_map_app {p q : ℤ} (h : p ≤ q)
    (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) :
    (diagram.map (opHomOfLE h)).app K = comparison K h := rfl

@[simp]
lemma inclusions_app_app (i : ℤᵒᵖ)
    (K : HomologicalComplex (FilteredObject C ℤᵒᵖ) c) :
    (inclusions.app i).app K = inclusion K i.unop := rfl

end CategoryTheory.HomologicalComplex.Filtered.Stage
