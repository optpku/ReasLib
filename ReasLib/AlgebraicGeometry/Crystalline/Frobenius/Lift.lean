/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Frobenius
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Absolute
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Crystalline.FrobeniusBase

variable {p : ℕ} [Fact p.Prime] {A : DividedPowerRing.{u}} 

end AlgebraicGeometry.Scheme.Crystalline.FrobeniusBase
