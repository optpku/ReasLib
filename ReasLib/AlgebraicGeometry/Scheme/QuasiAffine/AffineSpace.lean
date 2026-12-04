/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Quasi-affine schemes and affine space

This module re-exports Mathlib's theory of quasi-affine schemes, including the
open immersion into the spectrum of global sections. It also re-exports
relative affine space, its coordinate functions, and the correspondence
between morphisms over the base into affine space and choices of global
sections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IsQuasiAffine

end AlgebraicGeometry.Scheme.IsQuasiAffine
