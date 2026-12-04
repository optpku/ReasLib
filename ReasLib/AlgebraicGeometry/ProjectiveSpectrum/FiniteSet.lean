/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Basic projective spectrum imports

This module re-exports the scheme `Proj` of a graded ring, its structure
morphism to the spectrum of the degree-zero ring, and its affine cover by
the basic opens of positive-degree homogeneous elements. The affine charts
are spectra of the degree-zero parts of the corresponding localizations.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Proj

end AlgebraicGeometry.Proj
