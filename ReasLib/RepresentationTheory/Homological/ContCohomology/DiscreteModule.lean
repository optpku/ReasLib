/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import ReasLib.RepresentationTheory.Homological.ContCohomology.DiscreteCochains
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Topology.Algebra.Group.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Injective.Baer.Transfinite
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Adjunction
public import ReasLib.CategoryTheory.Action.ModuleCat.Cofree.Adjunction
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.ChangeOfScalars
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Dual tensor representations of discrete modules

For two discrete continuous modules `M` and `N` over a commutative ring,
`CategoryTheory.Action.ModuleCat.DiscreteModuleCat.dualTensorRep` forms
the underlying representation on `Mᵛ ⊗ N`. The diagonal action uses the
contragredient action on the linear dual of `M` and the given action on `N`.
-/

@[expose] public section

universe u

open CategoryTheory
open CategoryTheory.Action
open CategoryTheory.Action.ModuleCat
open scoped MonoidalCategory

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat

/-- The explicit contragredient diagonal tensor representation of two discrete modules. -/
noncomputable def dualTensorRep
    {R G : Type u} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M N : DiscreteModuleCat R G) : Rep R G :=
  Rep.of
    (((Rep.ActionToRep R G).obj M.obj).ρ.dual.tprod
      ((Rep.ActionToRep R G).obj N.obj).ρ)

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat
