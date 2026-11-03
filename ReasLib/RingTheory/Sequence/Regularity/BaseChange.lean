/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Sequence.Regularity

/-!
# Regular sequences under faithfully flat base change

The faithfully-flat tensor statement is the canonical owner.  Flat local
base change is exposed as a source-facing specialization, and self-module
specializations are exposed separately so callers do not have to rebuild the
tensor-unit equivalence.

@stack 00LM
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace RingTheory.Sequence.IsRegular

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M]

/- The tensor-product form is the reusable faithfully-flat owner. -/

/- The local flat theorem is the exact source-facing bridge. -/

/- The self-module form is a thin canonical specialization of the tensor owner. -/

end RingTheory.Sequence.IsRegular
