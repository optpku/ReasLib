/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.RingHom.IndSmooth.Basic
public import ReasLib.RingTheory.RingHom.Quotient

/-!
# Ind-smooth maps and nilpotent quotients

Ind-smoothness of a flat map can be tested after quotienting by a nilpotent
ideal in the source and its extension to the target.
-/

@[expose] public section

universe u v

namespace RingHom.IndSmooth

variable {R : Type u} {A : Type v}
variable [CommRing R] [CommRing A]

end RingHom.IndSmooth
