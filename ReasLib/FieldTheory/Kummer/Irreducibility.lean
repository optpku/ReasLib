/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.IsField
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Irreducibility of Kummer polynomials

This module re-exports Mathlib's Kummer theory, including criteria for
irreducibility of `X ^ n - C a` when `n` is odd and the description of cyclic
extensions by adjoining roots when the base field contains a primitive root of
unity of the required order. It also exposes the constructions for adjoining
a polynomial root and working with primitive roots of unity.
-/

@[expose] public section

open Polynomial

universe u

variable {k : Type u} [Field k]

