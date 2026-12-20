/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.Algebra.Homology.HomologicalComplex.Composition
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Nested-open restriction and Mayer--Vietoris hypercohomology

This leaf owns restriction of derived sections along `W ≤ U` in a fixed ringed space.  The
restriction-of-scalars functor is the data owner; the derived natural transformation, its
homology map, and the Mayer--Vietoris maps are named separately so later chapters can reuse them
without reconstructing scalar-change instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TopologicalSpace AlgebraicGeometry
open ComplexShape

noncomputable section

universe u

universe vC uC vD uD vE uE

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Sections

variable {X : RingedSpace.{u}}

/-- Restriction of section scalars along an inclusion `W ≤ U`. -/
@[stacks 08BX "nested-open section restriction"]
abbrev restrictionFunctor {W U : Opens X.carrier} (h : W ≤ U) :
    ModuleCat.{u} (sectionsRingOnOpen X W) ⥤ ModuleCat.{u} (sectionsRingOnOpen X U) :=
  ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom

/-- The underived section functor on `W`, followed by restriction of scalars to `Γ(U, 𝒪_X)`. -/
@[stacks 08BX "nested-open section restriction composite"]
abbrev restrictionComp {W U : Opens X.carrier} (h : W ≤ U) :
    X.Modules ⥤ ModuleCat.{u} (sectionsRingOnOpen X U) :=
  SheafOfModules.evaluation X.ringCatSheaf (op W) ⋙ restrictionFunctor h

namespace MayerVietoris

end MayerVietoris

end AlgebraicGeometry.RingedSpace.ModuleDerived.Sections

end
