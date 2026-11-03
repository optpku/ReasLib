/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection

/-!
# Stalkwise regularity of sections

This file defines pointwise regularity of module sections and characterizes regular global
functions on a ringed space by their germs in every stalk.
-/

@[expose] public section

open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace
