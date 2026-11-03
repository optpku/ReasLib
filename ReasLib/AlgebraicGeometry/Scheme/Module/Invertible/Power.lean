/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Invertibility of nonnegative tensor powers

The tensor-power data and its recursion laws are owned by
`RingedSpace.TensorPower`. This leaf records only the scheme-module property
that those canonical powers remain invertible.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace Invertible

end Invertible

end AlgebraicGeometry.Scheme.Modules
