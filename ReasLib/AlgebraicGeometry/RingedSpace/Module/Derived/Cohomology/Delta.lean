/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Composition
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Cohomological
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global cohomology as a cohomological delta functor

The total right-derived global-sections functor and homology define the module-valued
cohomological delta functor of a ringed space.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.CohomologicalDeltaFunctor
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open Opposite
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Delta

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Delta
