/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.WeilDivisor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Prime.PointClosure

/-!
# The key formula for divisors of meromorphic sections

This file defines the contribution of a prime divisor to the key formula and states the
equality between the resulting locally finite cycle and the boundary of the tame symbols.
-/

@[expose] public section

open CategoryTheory Function Set Topology
open AlgebraicGeometry.LocallyRingedSpace
open AlgebraicGeometry.Scheme.Modules.MeromorphicSection

noncomputable section

universe u v

namespace AlgebraicGeometry.CycleGroup

end AlgebraicGeometry.CycleGroup
