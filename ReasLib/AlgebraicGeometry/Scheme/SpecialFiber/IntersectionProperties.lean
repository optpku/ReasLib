/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.IntersectionPairing
public import ReasLib.LinearAlgebra.Matrix.NegativeSemidefinite

/-!
# Special-fibre components and matrix tools

This module collects imports for studying intersection matrices of special
fibres. The geometric import exposes the reduced components of the fibre, and
the matrix import makes available weighted kernel and matrix–vector order tools
used in semidefiniteness arguments.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators

universe u

namespace AlgebraicGeometry.Scheme.Hom.SpecialFiber

end AlgebraicGeometry.Scheme.Hom.SpecialFiber
