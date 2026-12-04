/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Affine
import ReasLib.AlgebraicGeometry.Scheme.Limit.Constructible
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.GeometricallyConnected
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.ConnectedComponents

/-!
# Geometric connectedness and finite-type approximation

This module re-exports geometric connectedness for schemes and the affine
finite-type approximation interface. Geometric connectedness of a fiber
requires its connectedness after extending the residue field to an algebraic
closure.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram
