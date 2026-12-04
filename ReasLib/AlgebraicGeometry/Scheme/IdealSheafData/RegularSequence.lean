/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Ideal subobjects and regular sequences

This module re-exports the passage from a closed subscheme's ideal-sheaf data to
its ideal subobject and module sheaf. It also brings the stalk-module API together
with regular sequences, whose successive elements act as nonzerodivisors on
the successive quotients.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSheafData
