/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.RingTheory.Pullback.Spectrum

/-!
# Spectra of surjective ring pullbacks

This module re-exports the scheme API and the prime-spectrum diagram associated
to a surjective ring pullback. The two ring projections induce maps from the
spectra of the two factors to the spectrum of the pullback ring. The maps
from the common target ring induce the other two sides of the diagram.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace SurjectiveRingPullbackSituation

variable {B A A' : Type u} [CommRing B] [CommRing A] [CommRing A']

end SurjectiveRingPullbackSituation
