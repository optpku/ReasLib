/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Standard
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Descent

/-!
# Standard syntomic morphisms and finite-type approximation

This module re-exports the affine finite-type approximation interface, the
standard syntomic condition on morphisms of affine schemes, and the interface
for descent of relative global complete intersections. A standard syntomic
morphism is characterized by the relative global complete intersection
condition on its map of global sections.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram
