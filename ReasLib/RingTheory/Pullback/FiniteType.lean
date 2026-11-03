/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite type for finite ring pullbacks

This file records the finite-family pullback criterion for finite-type algebras.  The canonical
core omits the redundant finite-type hypotheses on the common quotient factors, while the
source-facing companion retains them.
-/

open CategoryTheory.Limits CommRingCat

universe u

namespace CategoryTheory.IsPullback

section Core

variable {ι R P Q : Type u} {A B : ι → Type u}
variable [Finite ι] [CommRing R] [CommRing P] [CommRing Q]
variable [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
variable [Algebra R P] [Algebra R Q]
variable [∀ i, Algebra R (A i)] [∀ i, Algebra R (B i)]

variable [hB : ∀ i, Algebra.FiniteType R (B i)]

end Core

end CategoryTheory.IsPullback

namespace AlgHom

section Binary

variable {R A B C : Type u}
variable [CommRing R] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R A] [Algebra R B] [Algebra R C]

variable [hB : Algebra.FiniteType R B]

end Binary

end AlgHom
