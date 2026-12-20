/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Integrality over an ideal

This file owns the coefficientwise notion that an element is integral over an
ideal.  Its Rees-algebra characterization is stated through an explicit ring
homomorphism, so consumers do not need to install a polynomial algebra or a
scalar-tower instance locally.
-/

@[expose] public section

universe u v

open Polynomial

namespace ReesAlgebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The coefficient map from the Rees algebra of `I` to `S[X]` induced by a
ring homomorphism `φ : R →+* S`. -/
@[stacks 00H3 "Rees algebra coefficient map"]
noncomputable def polynomialMap (I : Ideal R) (φ : R →+* S) : reesAlgebra I →+* S[X] :=
  (Polynomial.mapRingHom φ).comp (reesAlgebra I).toSubring.subtype

/- Proof strategy: unfold `polynomialMap` and use `Polynomial.coe_mapRingHom`. -/

end ReesAlgebra

namespace RingHom

section Definition

variable {R : Type u} {S : Type v} [CommRing R] [Ring S]

/-- Definition 10.38.1 (Tag 00H2): `g` is integral over `I` along `φ` if it
satisfies a monic equation whose degree-`j` coefficient lies in
`I ^ (P.natDegree - j)`. -/
@[stacks 00H2 "integrality over an ideal"]
def IsIntegralOverIdeal (φ : R →+* S) (I : Ideal R) (g : S) : Prop :=
  ∃ P : R[X], P.Monic ∧ P.eval₂ φ g = 0 ∧
    ∀ j : ℕ, P.coeff j ∈ I ^ (P.natDegree - j)

/- Proof strategy: keep the same monic equation and apply `Ideal.pow_right_mono`
to every coefficient condition. -/

/- Proof strategy: the coefficient conditions for powers of `⊤` are vacuous. -/

/- Proof strategy: a monic polynomial satisfying the zero-ideal coefficient
conditions is a pure power of `X`, including the subsingleton edge case. -/

end Definition

section Rees

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/- Proof strategy: homogenize a coefficientwise monic equation for the forward
direction; for the reverse direction use
`Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_isIntegral`. -/

end Rees

section Operations

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/- Proof strategy: use `X` as the monic annihilating polynomial. -/

/- Proof strategy: use `isIntegralOverIdeal_iff_rees` and closure of integral
elements under addition in `S[X]`. -/

/- Proof strategy: transport the defining monic equation along `X ↦ -X`, or
use the Rees characterization and closure of integral elements under negation. -/

/- Proof strategy: combine `hx.add` with `hy.neg`. -/

/- Proof strategy: map the ordinary integral equation for `x` into `S[X]`,
then multiply integral elements over the Rees algebra. -/

end Operations

section Algebra

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/- Proof strategy: rewrite scalar multiplication as multiplication by
`algebraMap R S r` and use `IsIntegralElem.mul_isIntegralOverIdeal`. -/

/- Proof strategy: unfold `integralOverIdealSubmodule`. -/

end Algebra

section Map

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/- Proof strategy: install the algebra only inside the eventual proof and apply
`Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map`. -/

end Map

end RingHom
