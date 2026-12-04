/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.PrincipalQuotient
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.FiniteEtaleNeighborhood
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Finite étale covers and Noetherian punctured spectra

This module re-exports the modules for principal quotients of local rings and finite étale
neighborhoods of punctured spectra. It also exposes the Noetherian topology of prime spectra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsLocalRing A]

end AlgebraicGeometry.PuncturedSpectrum
