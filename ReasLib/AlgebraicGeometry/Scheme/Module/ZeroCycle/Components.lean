/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroCycle

/-!
# Component decompositions of zero cycles

This file defines zero cycles on reduced irreducible components, their multiplicity-weighted
locally finite sum, and the resulting decomposition of a zero-section cycle.
-/

@[expose] public section

open CategoryTheory Function Set Topology TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Absolute

variable {Y : Scheme.{u}}

end Absolute

section Relative

variable {S Y : Scheme.{u}} (f : Y ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
variable (δ : S → ℤ) [IsDimensionFunction δ]

end Relative

end AlgebraicGeometry.Scheme.Modules
