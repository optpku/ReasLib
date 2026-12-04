/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Diagram
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.FiniteType

/-!
# Ingredients for finite-type approximation of schemes

This module re-exports finite-type approximation diagrams, which bundle a
factorization of a composite of scheme morphisms through an intermediate
scheme and give a cone over the stagewise base changes. The other imports
provide the Noetherian scheme theory, the finite-presentation limit interface,
and the material on factorizations and finite type used in this setting.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram
