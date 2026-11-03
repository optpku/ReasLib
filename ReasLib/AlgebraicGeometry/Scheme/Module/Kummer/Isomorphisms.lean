/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Scalar
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kummer

open RingedSpace

variable {S : Scheme.{u}} {L N : S.Modules}

end AlgebraicGeometry.Scheme.Modules.Kummer
