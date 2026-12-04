/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalHomotopy
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Formal homotopies and minimal prime ideals

This module re-exports the formal homotopy framework for complete local algebras
and Mathlib's basic theory of minimal primes. A minimal prime over an ideal is a
prime ideal minimal under inclusion among the prime ideals containing it.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat
