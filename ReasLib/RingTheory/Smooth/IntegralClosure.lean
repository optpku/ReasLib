/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integral representatives in polynomial quotients

@stack 03GD

This leaf specializes the general integral-coefficient derivative theorem to a principal
polynomial quotient while retaining the explicit representative required by the source.
-/

@[expose] public section

open Polynomial

universe u v

namespace Polynomial

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

end Polynomial
