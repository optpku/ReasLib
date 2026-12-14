/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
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
    (I : CochainComplex.Plus (DecreasingFilteredObject.Finite.FilteredInjective.category C)) :
    CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ :=
  (CochainComplex.Plus.ι (DecreasingFilteredObject.Finite.FilteredInjective.category C) ⋙
    (DecreasingFilteredObject.Finite.FilteredInjective.inclusion C).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I

end CochainComplex.FilteredInjectivePlus
