/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.RegularFunctions

/-!
# Regular functions on affine space

This module re-exports classical regular functions on subsets of the
`k`-points of affine space. Such functions are locally ratios of polynomials
in the relative Zariski topology, with denominators that vanish nowhere on the
chosen neighborhoods. The exports include the subalgebra of regular functions
and its finite-dimensionality over a finite field in finitely many variables.
-/

@[expose] public section

noncomputable section

universe u

namespace MvPolynomial

end MvPolynomial
