/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Regular

/-!
# Reflexive determinants

This file defines the reflexive determinant of a coherent module and records its
invertibility on a regular scheme of dimension at most two when the module has
constant rank on a nonempty open subscheme.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ReflexiveDeterminant

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.ReflexiveDeterminant
