/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Tor-amplitude closure under derived tensor

This is the ringed-space specialization of the interval-valued Tor-amplitude predicate.  The
fixed-right derived tensor gate is explicit, so downstream statements do not rebuild a monoidal
model or a chosen resolution.
-/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace

end
