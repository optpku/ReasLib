/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.BaseField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Geometric prerequisites for relative Picard theory of curves

This module re-exports smoothness and projectivity for scheme morphisms, including
presentations by closed immersions into projective bundles. It also exports the
dimension-one variety condition for curves over a field and base-field conditions
expressed through global functions, function fields, and closed-point residue fields.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelativePicard

end AlgebraicGeometry.RelativePicard
