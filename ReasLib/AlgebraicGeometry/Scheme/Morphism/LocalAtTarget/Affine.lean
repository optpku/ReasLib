/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Local

/-!
# Affine morphisms and locality on the target

This module re-exports the affine-cover criterion for affine morphisms:
an affine open cover of the target suffices to check that the inverse images
of affine opens are affine. It also brings in the fpqc topology on schemes
and the categorical framework for local morphism properties.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsAffineHom

end AlgebraicGeometry.IsAffineHom
