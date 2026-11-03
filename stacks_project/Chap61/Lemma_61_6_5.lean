/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndZariski.WLocal
import StacksCheckRecall

/-!
# Lemma 61.6.5

A ring map that identifies local rings, with w-local spectra and a w-local
spectrum map, is ind-Zariski.
-/

@[expose] public section

universe u

open PrimeSpectrum

/- Lemma 61.6.5: if `f : A →+* B` identifies local rings, `PrimeSpectrum A` and
`PrimeSpectrum B` are w-local, and `comap f` is w-local, then `f` is
ind-Zariski. -/

/- Under the w-local hypotheses, a ring map is
ind-Zariski if and only if it identifies local rings. -/

