/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet

/-!
# Basic opens of `Proj`

This module re-exports the projective spectrum API through Mathlib's `Basic` module and
ReasLib's `FiniteSet` module. It provides access to the identity
`D₊(f * g) = D₊(f) ∩ D₊(g)` and to the affine description of `D₊(f)` as the spectrum
of the degree-zero part of the localization at `f` when `f` is homogeneous of positive degree.
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry.Proj

end AlgebraicGeometry.Proj
