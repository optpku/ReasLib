/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Derived pullback and pushforward adjunction for schemes

This module makes the ringed-space adjunction between left derived pullback
and right derived pushforward available alongside the basic scheme API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
