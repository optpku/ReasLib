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

@[expose] public section

noncomputable section

open CategoryTheory Limits Abelian

universe u

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat

variable {R G : Type u} [CommRing R] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat
