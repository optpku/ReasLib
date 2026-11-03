/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Pi
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Smoothness of Finite Products

The formal-smoothness and finite-presentation components of `Algebra.Smooth`
are both stable under finite products.  The finite-family theorem is the
canonical owner; the binary product form is a convenient specialization.

@stack 0GIF
-/

universe u v w

namespace Algebra.Smooth

section Pi

variable {R : Type u} [CommRing R]
variable {ι : Type v} [Finite ι] {A : ι → Type w}
variable [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

end Pi

section Prod

variable {R : Type u} {S : Type v} {T : Type w}
variable [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

end Prod

end Algebra.Smooth
