/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction

/-!
# Meromorphic functions on quasi-compact schemes

This file records the power-torsion behavior of global meromorphic functions that vanish on a
basic open of a quasi-compact scheme.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [CompactSpace X]

end AlgebraicGeometry
