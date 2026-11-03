/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Tor-amplitude and derived pullback

The ringed-space statement is a source-facing specialization of the generic derived pullback
construction.  The interval and object are the only mathematical inputs; ordinary additive and
derived-category structures are supplied by the canonical module-sheaf instances.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace
open scoped RingedSpace.Hom RingedSpaceDerivedPullback

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Pullback

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Pullback
