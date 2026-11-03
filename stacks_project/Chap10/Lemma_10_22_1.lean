/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Connected.Idempotent
import StacksCheckRecall

/-!
# Closed unions of connected components

@stack 04PP
-/

@[expose] public section

@[stacks 04PP "idempotent-generated ideals are pure"]
#check @Ideal.IsGeneratedByIdempotents.pure

@[stacks 04PP "pure-ideal zero-locus uniqueness"]
#check @Ideal.zeroLocus_inj_of_pure
