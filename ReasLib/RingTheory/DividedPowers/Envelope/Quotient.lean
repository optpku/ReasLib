/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.DividedPowers.Envelope
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import ReasLib.RingTheory.DividedPowers.Extension

/-!
# Quotient ideals for divided-power envelopes

Given an envelope over an algebra `B'` and an ideal `K` of `B'`,
`DividedPowerEnvelope.kernelIdeal` defines the ideal in the envelope generated
by the positive divided powers of the images of elements of `K`. Quotienting
by this ideal kills those divided powers, including the images themselves in
degree one for elements mapped into the distinguished divided-power ideal.
-/

@[expose] public section

universe u

open DividedPowers

namespace DividedPowerEnvelope

/-- The ideal generated in the envelope carrier by positive divided powers of elements of an ideal. -/
def kernelIdeal
    {A B' : Type u} [CommRing A] [CommRing B'] [Algebra A B']
    {I : Ideal A} {γ : DividedPowers I} {J' : Ideal B'}
    (hIJ' : Ideal.map (algebraMap A B') I ≤ J')
    (E' : DividedPowerEnvelope I γ (algebraMap A B') J' hIJ')
    (K : Ideal B') : Ideal E'.D :=
  Ideal.span {x | ∃ n : ℕ, n ≠ 0 ∧ ∃ k : B', k ∈ K ∧
    x = dpow E'.D.dividedPowers n (E'.toD k)}

end DividedPowerEnvelope
