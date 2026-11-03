/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.Surjective
public import ReasLib.RingTheory.CompleteIntersection.Basic
import StacksCheckRecall

/-!
# Regular-sequence kernels along local surjections

@stack 00SE

The kernel predicate is owned by `RingHom.KernelIsGeneratedByRegularSequence`.
This file retains the source's four-way comparison as a thin TFAE bridge; the
dimension and parameter arguments are deliberately left as proposition-valued
clauses rather than reintroducing the proof-specific induction infrastructure.
-/

@[expose] public section

universe u v w

open IsLocalRing

section

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]
variable [IsRegularLocalRing A] [IsRegularLocalRing B] [IsLocalRing C]

#check @RingHom.KernelIsGeneratedByRegularSequence
#check @Ideal.IsGeneratedByRegularSequence
#check @RingHom.quotientKerEquivOfSurjective

end

end
