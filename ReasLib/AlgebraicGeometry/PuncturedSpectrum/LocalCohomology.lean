/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Affine
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Local cohomology of affine punctured spectra

Local-cohomology and regular-sequence obstructions to affineness of punctured spectra.
-/

@[expose] public section

open AlgebraicGeometry IsLocalRing

universe u v

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsLocalRing A]

end AlgebraicGeometry.PuncturedSpectrum
