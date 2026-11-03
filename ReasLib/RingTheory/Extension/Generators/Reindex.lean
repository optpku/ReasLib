/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Extension.Generators
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing algebra generators

This file owns the canonical presentation morphisms induced by an equivalence of generator
types.  It is independent of cotangent modules and homological complexes.
-/

@[expose] public section

noncomputable section

universe u v w x

namespace Algebra.Generators

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {ι : Type w} {ι' : Type x}

end Algebra.Generators
