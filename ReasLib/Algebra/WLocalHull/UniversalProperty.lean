/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.Algebra.WLocalHull.Properties

/-!
# Universal property of w-localization

The constructed algebra map `A → A_w` is universal among maps into rings whose
prime spectra are w-local: such a map factors uniquely through a w-local map of
spectra.
-/

@[expose] public section

universe u v

open PrimeSpectrum

namespace Algebra.WLocalHull

variable {A : Type u} [CommRing A]

end Algebra.WLocalHull
