/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.Scheme.OverField.CompleteLocalRing
public import ReasLib.RingTheory.PowerSeries.Multicross

/-!
# Multicross rings and completed local rings

This module re-exports tools for completed local rings of schemes over a field and
the multicross ring, the subring of a finite product of one-variable power series
rings whose constant coefficients agree. It also exposes algebraic closures and
Jacobson spaces.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
