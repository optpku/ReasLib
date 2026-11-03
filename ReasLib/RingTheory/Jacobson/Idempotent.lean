/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Jacobson.Ideal
public import ReasLib.Algebra.Group.Idempotent.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Idempotents modulo ideals in the Jacobson radical

@stack 09XF

Reduction modulo an ideal contained in the Jacobson radical is injective on idempotent elements.
-/

@[expose] public section

universe u

variable {A : Type u} [CommRing A]

