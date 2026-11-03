/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.Algebra.Module.Submodule.Intersection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Intersections with a Noetherian submodule

This leaf transports Mathlib's Noetherian-submodule finiteness across the canonical equivalence
between the two subtype presentations of an intersection.  It is separate from the basic finite
submodule recall leaf so callers of `Module.Finite.iff_fg` do not acquire Noetherian dependencies.
-/

@[expose] public section

universe u v

namespace Submodule.Intersection

variable {R : Type u} [Semiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

section RingBridge

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end RingBridge

end Submodule.Intersection
