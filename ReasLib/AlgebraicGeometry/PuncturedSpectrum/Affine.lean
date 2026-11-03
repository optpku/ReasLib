/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Affine punctured spectra

Criteria for the punctured spectrum of a local ring to be affine, and the dimension
characterization in the Noetherian case.
-/

@[expose] public section

open AlgebraicGeometry IsLocalRing

universe u v

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsLocalRing A]

variable [IsNoetherianRing A]

end AlgebraicGeometry.PuncturedSpectrum
