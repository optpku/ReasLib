/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Affine
import ReasLib.AlgebraicGeometry.Scheme.Limit.Constructible
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.GeometricallyReduced.Constructible

/-!
# Geometric reducedness and finite-type approximation

This module re-exports geometric reducedness for schemes and the affine
finite-type approximation interface. A fiber is geometrically reduced if it
remains reduced after every extension of its residue field.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram
