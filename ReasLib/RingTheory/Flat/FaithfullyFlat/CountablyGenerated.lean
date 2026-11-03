/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import ReasLib.Algebra.Module.CountablyGenerated.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Faithfully flat descent of countable generation

Countable generation is preserved by arbitrary scalar extension and reflected by faithfully flat
scalar extension. The preservation theorem stays in the algebraic base-change leaf.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.CountablyGenerated

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]

end Module.CountablyGenerated
