/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.Local.WLocal
import StacksCheckRecall

/-!
# Lemma 61.6.4

A ring map that identifies local rings, with w-local spectra, a w-local
spectrum map, and a bijection on connected components, is an isomorphism.
-/

@[expose] public section

universe u

open PrimeSpectrum

/- Lemma 61.6.4: if `f : A →+* B` identifies local rings, `PrimeSpectrum A` and
`PrimeSpectrum B` are w-local, `comap f` is w-local, and
`(continuous_comap f).connectedComponentsMap` is bijective, then `f` is
bijective. -/

