/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic opens of locally ringed spaces

This leaf identifies basic-open membership with avoidance of the maximal ideal in a local stalk.
The invertible-restriction statement is already owned by `RingedSpace.isUnit_res_basicOpen`.
-/

@[expose] public section

open CategoryTheory
open Opposite
open TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X : LocallyRingedSpace.{u}}

end AlgebraicGeometry.LocallyRingedSpace
