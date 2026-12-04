/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Diagram
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Existence

/-!
# Affine inputs for finite-type approximation of schemes

This module re-exports the factorization diagrams used in scheme approximation
and the directed algebra approximation imports used in the affine setting.
It also makes available limits of schemes and the finite-type and
finite-presentation APIs for scheme morphisms.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram
