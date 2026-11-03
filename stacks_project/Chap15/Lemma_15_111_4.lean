/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Invariant.FixedPoints.IdealQuotient.Spectrum

/-!
# Lemma 15.111.4

@stack 0H35
-/

@[expose] public section

universe u v

open Polynomial

/- Lemma 15.111.4 (current Stacks section: Lemma 15.112.4, tag `0H35`):
for a finite group acting on a commutative ring `R` and an ideal `J` of `FixedPoints.subring R G`,
the canonical map `FixedPoints.subring R G ⧸ J →
FixedPoints.subring (R ⧸ FixedPoints.Quotient.ideal J) G` has the monic-polynomial and kernel-power
properties below; consequently it is integral, induces a homeomorphism on spectra, and has
purely inseparable residue fields. The shared owner uses `FixedPoints.Quotient` so the quotient
action is explicit and reusable.
-/

/- Lemma 15.111.4 (1): the monic polynomial clause. -/

/- Lemma 15.111.4 (2): the kernel power clause. -/

/- Lemma 15.111.4 (3): integrality. -/

/- Lemma 15.111.4 (4): the spectrum homeomorphism. -/

/- Lemma 15.111.4 (5): purely inseparable residue fields. -/

