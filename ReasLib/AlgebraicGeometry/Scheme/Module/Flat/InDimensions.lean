/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Locus.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ClosedPoint.Specialization.Chain
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.BaseChange

/-!
# Flatness in sufficiently large dimensions

This module defines flatness of a scheme module over a base in dimensions at least a fixed
natural number and gives its pointwise characterization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
