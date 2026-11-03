/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.Grading.Quotient
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.StrictTransform
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Projective spectra of Rees algebra quotients

The quotient map of Rees algebras induces a continuous map on projective
spectra, identifying the strict transform of a prime vanishing locus.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry

namespace ReesAlgebra

variable {A : Type u} [CommRing A]

end ReesAlgebra
