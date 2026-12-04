/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Affine
import ReasLib.AlgebraicGeometry.Scheme.Limit.Constructible
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.GeometricallyIrreducible
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.IrreducibleComponents

/-!
# Geometric irreducibility and finite-type approximation

This module re-exports the affine setting for finite-type approximation and
Mathlib's theory of geometrically irreducible morphisms. A morphism is
geometrically irreducible when every pullback along a field-valued point is
irreducible. The theory includes the fibrewise criterion and stability under
base change.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram
