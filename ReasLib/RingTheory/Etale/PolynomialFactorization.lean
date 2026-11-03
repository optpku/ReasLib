/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Etale-local lifting of polynomial factorizations

@stack 0ALH
@stack 07M1

Coprime polynomial factorizations modulo an ideal lift after an etale base change which leaves the
quotient unchanged.  The monic and unit-leading-coefficient forms are exposed separately.
-/

open Polynomial

universe u

namespace Algebra

variable {A : Type u} [CommRing A]

end Algebra
