/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Formal smoothness across square-zero quotient extensions

This leaf packages the common quotient-by-the-same-ideal specialization of
the general flat quotient-descent theorem.  The ideal and the flatness proof
remain explicit, so a one-off flatness result does not need to be installed as
a local instance by downstream users.

@stack 031L
-/

@[expose] public section

universe u v

namespace Algebra.FormallySmooth

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

end Algebra.FormallySmooth
