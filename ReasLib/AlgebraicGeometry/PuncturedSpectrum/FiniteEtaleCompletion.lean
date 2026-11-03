/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Completion
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.PrincipalQuotient
public import Mathlib.RingTheory.Henselian

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

end AlgebraicGeometry.PuncturedSpectrum
