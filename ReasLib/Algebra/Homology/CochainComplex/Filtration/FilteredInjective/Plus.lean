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

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-Below Filtered-Injective Presentations

This leaf converts the bounded-below-complex presentation in the filtered-injective full
subcategory into the canonical `FilteredInjectivePlus` owner.  It removes repeated local subtype
packages from horseshoe and resolution arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Forget a bounded-below complex in the filtered-injective full subcategory to a complex of
finite filtered objects. -/
noncomputable abbrev fromSubcategory
    (I : CochainComplex.Plus (FilteredObject.Finite.FilteredInjective.category C)) :
    CochainComplex (FilteredObject.Finite C ℤᵒᵖ) ℤ :=
  (CochainComplex.Plus.ι (FilteredObject.Finite.FilteredInjective.category C) ⋙
    (FilteredObject.Finite.FilteredInjective.inclusion C).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I

end CochainComplex.FilteredInjectivePlus
