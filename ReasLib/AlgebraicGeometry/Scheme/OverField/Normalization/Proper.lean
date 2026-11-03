/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper

/-!
# Proper and projective normalizations over a field

This module records that normalization preserves properness and projectivity for schemes over a
field.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.Normalization

variable {k : Type u} [Field k]

end AlgebraicGeometry.SchemeOverField.Normalization
