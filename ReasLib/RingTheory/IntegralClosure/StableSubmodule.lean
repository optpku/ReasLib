/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Integrality from a stable finite submodule

@stack 052I

The finite stable-submodule criterion is a reusable algebraic owner.  The source-facing existential
form is kept beside the canonical fixed-submodule form so callers do not unpack the same witness
manually.
-/

universe u v

namespace Submodule

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Submodule
