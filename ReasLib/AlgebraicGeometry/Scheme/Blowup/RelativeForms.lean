/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalProjectiveBundle
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic

/-!
# Relative differential forms on a blowup

This file records the comparison maps of relative differential forms along a blowup of a smooth
scheme along a smooth closed center, together with the derived restriction comparison from the
blowup to its exceptional divisor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSite.Hom.DerivedAdjunction
open RingedSpace.moduleDerivedPushforward
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

variable {S X X' : Scheme.{u}}

end AlgebraicGeometry.IsBlowup
