/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Trivial Picard groups of the integers and polynomial rings

The Picard group, which classifies invertible modules up to isomorphism, is
trivial for the integers and for polynomial rings in one or two variables over
a field. This module states those three cases as `Subsingleton` results using
Mathlib's Picard group instances.
-/

@[expose] public section

universe u

/-- The Picard group of a polynomial ring over a field is subsingleton. -/
theorem CommRing.Pic.subsingletonPolynomial {k : Type u} [Field k] :
    Subsingleton (CommRing.Pic (Polynomial k)) := inferInstance

/-- The Picard group of the integers is subsingleton. -/
theorem CommRing.Pic.subsingletonInt : Subsingleton (CommRing.Pic ℤ) := inferInstance

/-- The Picard group of a two-variable polynomial ring over a field is subsingleton. -/
theorem CommRing.Pic.subsingletonMvPolynomial {k : Type u} [Field k] :
    Subsingleton (CommRing.Pic (MvPolynomial (Fin 2) k)) := inferInstance

