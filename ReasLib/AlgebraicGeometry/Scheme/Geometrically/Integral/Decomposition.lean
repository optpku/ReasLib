/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Geometric integrality and schemes over a field

This module re-exports Mathlib's theory of geometric integrality, which concerns
schemes that remain integral after extension of the base field. It also exports
ReasLib's treatment of schemes over a field as objects over its spectrum, with
open subschemes and their inclusion morphisms.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.SchemeOverField.GeometricallyIntegral

variable {k : Type u} [Field k]

end AlgebraicGeometry.SchemeOverField.GeometricallyIntegral
