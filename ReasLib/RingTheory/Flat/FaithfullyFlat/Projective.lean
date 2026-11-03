/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Faithfully flat descent of projective modules

This leaf owns the arbitrary-module form of faithfully flat projective
descent. It is deliberately separate from finite projectivity: no finiteness
assumption belongs to this statement.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.Projective

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M]

end Module.Projective
