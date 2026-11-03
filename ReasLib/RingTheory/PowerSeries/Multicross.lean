/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic

@[expose] public section

universe u

namespace Multicross

/-- The subring of `n`-tuples of power series whose constant coefficients all agree. -/
noncomputable def ring (k : Type u) [Field k] (n : ℕ) : Subring (Fin n → PowerSeries k) :=
  ⨅ first : Fin n, ⨅ second : Fin n,
    RingHom.eqLocus
      (PowerSeries.constantCoeff.comp (Pi.evalRingHom (fun _ : Fin n ↦ PowerSeries k) first))
      (PowerSeries.constantCoeff.comp (Pi.evalRingHom (fun _ : Fin n ↦ PowerSeries k) second))

end Multicross
