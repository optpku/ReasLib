/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic.BaseChange
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Base-change preliminaries for adic Taylor constructions

This module re-exports scalar extension and its principal-adic completion for
modules and their homomorphisms, together with basic operations on finite tuples.
The Taylor setting uses a smooth algebra surjecting onto a quotient in which
`p` is nilpotent, and the divided-power envelope of the kernel.
-/

@[expose] public section

noncomputable section

set_option backward.privateInPublic true

open CategoryTheory DPPolynomial.DeRham DividedPowerEnvelope
open scoped TensorProduct Classical

universe u

variable {A : Type u} [CommRing A] (p : ℕ) [Fact (Nat.Prime p)]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (I : Ideal A) (γ : DividedPowers I)
variable {C : Type u} [CommRing C] [Algebra A C]
variable {P' : Type u} [CommRing P'] [Algebra A P']
variable (π' : P' →ₐ[A] C)
variable (hπ' : Function.Surjective π')
variable (J' : Ideal P')
variable (hJ' : J' = RingHom.ker π'.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = (⊥ : Ideal C))
variable (hpnil : IsNilpotent (p : C))
variable (hIJ' : Ideal.map (algebraMap A P') I ≤ J')
variable (E' : DividedPowerEnvelope I γ (algebraMap A P') J' hIJ')

variable [Algebra.Smooth A P']

namespace Connection.Adic

variable {p I γ π' hπ' J' hJ' hIC hpnil hIJ' E' hE'}

end Connection.Adic
