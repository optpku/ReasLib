/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.FinitePresentation
import ReasLib.AlgebraicGeometry.Scheme.Limit.Constructible

/-!
# Fibre dimension and finite-type approximation

This module re-exports the affine setting for finite-type approximation of
schemes together with the theory of fibre-dimension loci for morphisms of
finite presentation. These loci describe where the fibre dimension satisfies
a given bound or equals a specified value.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram
