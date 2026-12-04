/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Adjunction
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Injective
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.ChangeOfScalars

/-!
# Cohomology of discrete continuous module actions

This module gathers the ingredients for studying cohomology of module actions
with open stabilizers. It re-exports the scalar action on `Ext`, the construction
of `Ext` in categories with enough injectives, and the comparison of `Ext` along
exact adjunctions. For discrete continuous actions it exposes the open-stabilizer
framework for injectives and maps for changing scalars.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Abelian

universe u

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat

variable {R G : Type u} [CommRing R] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat
