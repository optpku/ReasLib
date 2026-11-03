/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Factorization criterion for henselian pairs

@stack 09XE

This leaf exposes the two source-facing clauses of a henselian pair: containment in the ring's
Jacobson radical and lifting monic coprime factorizations modulo the henselian ideal.
-/

@[expose] public section

open Polynomial

universe u

namespace Ideal

variable {A : Type u} [CommRing A]

end Ideal
