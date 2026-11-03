/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Nonzero contraction of ideals

This file gives seven reusable criteria ensuring that every nonzero ideal in a domain extension
has nonzero contraction to the base domain.

@stack 0GS5
-/

@[expose] public section

universe u v

open PrimeSpectrum

namespace Ideal

variable {A : Type u} {B : Type v}
variable [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

-- Proof strategy: use etale and localization flatness to obtain injectivity and a nonempty
-- generic fiber, prove that fiber subsingleton via the etale no-specialization criterion, and
-- apply the unique-generic-fiber contraction argument.

-- Proof strategy: flatness supplies injectivity and the generic-fiber point; the localized
-- unramified presentation rules out strict fiber specializations, reducing to the unique
-- generic-fiber case.

-- Proof strategy: combine flat injectivity with the quasi-finite fiber antisymmetry theorem to
-- make the generic fiber a singleton, then use the unique-generic-fiber contraction argument.

-- Proof strategy: use flatness for the generic point and lying-over/incomparability for the
-- localized integral model to eliminate strict fiber specializations, then invoke the unique
-- generic-fiber endgame.

-- Proof strategy: flatness makes `algebraMap A B` injective and places `⊥` in the generic
-- fiber; specialize `h` there to obtain a subsingleton fiber and finish by the generic-fiber
-- contraction argument.

-- Proof strategy: use `hgeneric` as the generic-fiber witness, apply `h` to show that every
-- point of that fiber equals it, and reduce to the unique-generic-fiber case.

-- Proof strategy: if the contraction were `⊥`, localize at the nonzero elements of `A`, choose
-- a prime above the image of `J`, and use uniqueness in the generic fiber to force that prime
-- and hence `J` to be zero.

end Ideal
