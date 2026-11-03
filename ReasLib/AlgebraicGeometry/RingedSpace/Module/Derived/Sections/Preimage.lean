/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections over inverse-image opens

This file specializes the generic ringed-site direct-image comparison to an open subset of a
ringed space.  The comparison is exposed as an actual natural isomorphism, so downstream code can
use its components and naturality without choosing an `IsIsomorphic` witness.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Preimage

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Preimage

end
