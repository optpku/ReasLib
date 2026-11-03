/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.QuasiFinite.BaseChange
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.122.9

The pointwise locus and spectrally-surjective descent criteria are owned by
`ReasLib.RingTheory.QuasiFinite.BaseChange`; unconditional stability is the
canonical Mathlib ring-hom property.

@stack 00PP
-/

/- Lemma 10.122.9 (1): the quasi-finite locus after base change is the inverse
image of the original quasi-finite locus. -/

/- Lemma 10.122.9 (2): a spectrally surjective base change detects global
quasi-finiteness. -/

/- Lemma 10.122.9 (3): every base change of a quasi-finite ring map is
quasi-finite. -/

#check @Algebra.FiniteType.baseChange
#check @Algebra.QuasiFinite.baseChange
#check @RingHom.QuasiFinite.isStableUnderBaseChange
