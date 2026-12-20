/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived restriction to open subspaces

This file owns derived categories of modules on open subspaces and the functors induced by
restriction.  The comparison isomorphisms are stated at the `mapDerivedCategory` level so that
downstream arguments can work directly with complexes and with arbitrary derived objects.
-/

open AlgebraicGeometry
open CategoryTheory
open ComplexShape
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The derived category `D(𝒪_U)` of modules on the open subspace `U` of `X`. -/
@[stacks 08DP "derived category on an open subspace"]
abbrev moduleDerivedOnOpen (X : RingedSpace.{u}) (U : Opens X.carrier) :=
  DerivedCategory (openSubspaceModuleCategory X U)

namespace OpenSubspace.Restriction

end OpenSubspace.Restriction

/-- The representative obtained by restricting a chosen cochain-complex preimage of a derived
module to the open subspace `U`. -/
abbrev restrictedModuleDerivedOnOpen
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K : DerivedCategory (RingedSpace.Modules X)) :
    moduleDerivedOnOpen X U :=
  DerivedCategory.Q.obj
    ((moduleRestrictionComplexToOpen X U).obj (DerivedCategory.Q.objPreimage K))

end AlgebraicGeometry.RingedSpace
