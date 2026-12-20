/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The multicross ring of formal power series

For a field `k`, `Multicross.ring k n` is the subring of the product of `n` copies
of `k⟦X⟧` in which all coordinates have the same constant coefficient. It is
defined as the intersection of the equalizers of the pairwise constant-coefficient
maps.
-/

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
