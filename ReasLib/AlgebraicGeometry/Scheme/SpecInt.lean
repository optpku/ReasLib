/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# The spectrum of the lifted integers

This is the base of the terminal maps given by `specULiftZIsTerminal`.
Use `Spec (.of ℤ)` directly for the unlifted spectrum.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The terminal scheme in universe `u`, with integers lifted to the same universe. -/
abbrev specULiftZ : Scheme.{u} := Spec (.of (ULift.{u} ℤ))

/-- Unfold the base to work with the ring of lifted integers. -/
theorem specULiftZ_eq : specULiftZ.{u} = Spec (.of (ULift.{u} ℤ)) := rfl

end AlgebraicGeometry.Scheme
