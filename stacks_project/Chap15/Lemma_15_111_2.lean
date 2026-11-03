/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Invariant.Quotient.Spectrum

/-!
@stack 09EG
-/

@[expose] public section

open PrimeSpectrum
open scoped Pointwise

universe u v

/- Lemma 15.111.2 (current Stacks numbering: Lemma 15.112.2, tag `09EG`):
if a finite group acts on a commutative ring and stabilizes an ideal `I`, then
the canonical map `R^G / (I ∩ R^G) → (R / I)^G` is integral, its spectrum map is a
homeomorphism, and its residue-field extensions are purely inseparable. -/

