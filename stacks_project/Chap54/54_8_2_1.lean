/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Torsion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom

universe u

/- 54.8.2.1: For a normal modification over a two-dimensional local normal Nagata domain,
sections of the zero scheme cut out by a nonzero `a`, modulo constants, identify with
the `a`-torsion submodule of `H¹(X, 𝒪_X)`. -/

