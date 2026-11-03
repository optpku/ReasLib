/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Krull dimension of a principal quotient

The reusable core is stated for an element of the Jacobson radical.  The local-ring results are
specializations obtained by replacing the Jacobson radical with the maximal ideal.
-/

@[expose] public section

universe u

open IsLocalRing

variable {R : Type u} [CommRing R]

