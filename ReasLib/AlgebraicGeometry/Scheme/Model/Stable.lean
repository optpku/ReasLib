/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Model.FiniteType
public import ReasLib.AlgebraicGeometry.Curve.StableOfGenus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Stable

/-!
# Stable models of curves

This module re-exports flat finite-type models over a discrete valuation
ring, with their chosen generic-fiber identifications. Its public imports
also cover stability of nodal families of curves and the specification of
their genus.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.Model

end AlgebraicGeometry.Scheme.Hom.Model
