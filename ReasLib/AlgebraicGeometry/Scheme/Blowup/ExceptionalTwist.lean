/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic

/-!
# Twists along the exceptional divisor of a blowup

This module collects the ingredients for studying powers of the exceptional
ideal and their derived direct images along the blowup. It re-exports the Rees
construction, the ideal sheaf of an effective Cartier divisor, multiplication
of tensor powers, and derived functors for sheaves of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup

variable {X : Scheme.{u}} {I : X.IdealSheafData}

end AlgebraicGeometry.Blowup
