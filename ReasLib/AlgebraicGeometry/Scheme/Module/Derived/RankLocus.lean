/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.Algebra.Homology.DerivedCategory.ResidueField.MinimalFreeModel
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Locus.Flat

@[expose] public section

/-!
# Rank loci of derived modules

This module constructs the degreewise rank locus of a derived module and records its
geometric and base-change properties at the lower endpoint of a Tor-amplitude interval.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X : Scheme.{u}}

/-- The rank-`r` locus of degree-`a` cohomology is the corresponding Fitting rank locus. -/
def rankLocus (E : RingedSpace.ModuleDerived X.toRingedSpace) (a : ℤ) (r : ℕ) :
    Scheme.{u} :=
  Scheme.fittingRankLocus (RingedSpace.ModuleDerived.cohomologySheaf E a) r

/-- The canonical morphism from a derived rank locus to its ambient scheme. -/
def rankLocusι (E : RingedSpace.ModuleDerived X.toRingedSpace) (a : ℤ) (r : ℕ) :
    rankLocus E a r ⟶ X :=
  Scheme.fittingRankLocusι (RingedSpace.ModuleDerived.cohomologySheaf E a) r

end AlgebraicGeometry.Scheme.ModuleDerived
