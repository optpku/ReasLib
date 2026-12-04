/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.LocalCohomology.BaseChange

/-!
# Base change imports for Gysin maps on cohomology

This module collects the cohomological Gysin imports and the base-change imports
for local cohomology with support in a closed subscheme. It also re-exports derived
adjunction and cohomology maps obtained by applying derived global sections to
maps into direct images.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Gysin.BaseChange

variable {Z' X' S' Z X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.DeRham.Gysin.BaseChange

namespace AlgebraicGeometry.Scheme.DeRham.Gysin

variable {Z' X' S' Z X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.DeRham.Gysin

end
