/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
The local ring and its strict henselization are represented in a common universe
because their spectrum morphism lives in `Scheme.{u}`. This is a representation
convention, not a mathematical size assumption.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable (Ash : Type u) [CommRing Ash] [Algebra A Ash] [IsStrictHenselizationOf A Ash]

end AlgebraicGeometry.PuncturedSpectrum
