/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.Spectrum.Prime.Irreducible
public import ReasLib.RingTheory.Spectrum.Prime.Localization.Homeomorph
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Irreducibility under prime-spectrum maps and localization

These ring-level statements are independent of algebraic geometry presentations.  Keeping them
under `PrimeSpectrum` lets affine and field-extension arguments reuse the same descent and
localization steps without importing a chapter support file.
-/

@[expose] public section

universe u v

namespace PrimeSpectrum

end PrimeSpectrum
