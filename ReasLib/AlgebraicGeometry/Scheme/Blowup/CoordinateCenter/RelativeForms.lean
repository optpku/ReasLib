/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalProjectiveBundle
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic

/-!
# Relative differential forms on coordinate-center blowups

This file records the canonical pushforward comparisons of relative differential forms for
the blowup of affine space along a coordinate center, together with the derived restriction
map from the blowup to the exceptional divisor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup.CoordinateCenter

end AlgebraicGeometry.Blowup.CoordinateCenter
