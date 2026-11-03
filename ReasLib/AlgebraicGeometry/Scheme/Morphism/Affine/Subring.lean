/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism

/-!
# Affine spectrum morphisms from subrings

This module records element-existence consequences for a proper subring whose induced morphism of
affine spectra is a universal homeomorphism.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.UniversalHomeomorphism

variable {B : Type u} [CommRing B]

end AlgebraicGeometry.UniversalHomeomorphism
