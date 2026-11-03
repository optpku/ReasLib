/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Cotangent
public import ReasLib.RingTheory.Extension.Cotangent.ExtOne
public import ReasLib.RingTheory.RingHom.SquareZero.AlgebraExtension

/-!
# Polynomial lifts of square-zero algebra extensions

A polynomial presentation lifts through a square-zero algebra extension. Its
restriction to the presentation kernel induces a conormal map and an Ext¹ class.
-/

@[expose] public section

noncomputable section

universe u

open Algebra Algebra.Generators Algebra.Extension
open MvPolynomial

namespace RingHom.SquareZeroExtension

variable {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

end RingHom.SquareZeroExtension
