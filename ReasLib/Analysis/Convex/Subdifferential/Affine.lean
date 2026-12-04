/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ReasLib.Analysis.Convex.Subdifferential.DirectionalDerivative
public import ReasLib.Analysis.Convex.SubdifferentialAffine

/-!
# Subdifferentials under affine precomposition

This module re-exports the subgradient rules for affine precomposition.
These include pullback of a subgradient by the linear part of the affine map
and equality with the set of pulled-back subgradients under an interior
effective-domain hypothesis. It also exports the directional-derivative
bounds used in the subgradient calculus.
-/

/- Compatibility interface: mathematical declarations are provided by the canonical module. -/
