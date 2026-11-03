/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import ReasLib.RingTheory.Finiteness.Projective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale-local lifting of finite projective modules

@stack 07M5

A finite projective module over a quotient lifts after an etale base change which leaves the
quotient unchanged.
-/

@[expose] public section

universe u v

namespace Algebra

variable {A : Type u} [CommRing A]
variable (I : Ideal A)
variable {Pbar : Type v} [AddCommGroup Pbar] [Module (A ⧸ I) Pbar]

end Algebra
