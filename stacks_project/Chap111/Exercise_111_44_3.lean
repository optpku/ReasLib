/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Surface.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Exercise 111.44.3: over an algebraically closed field `k`, a projective
surface `X` admits a proper closed subscheme `Z ⊂ X`, recorded as
`Z : X.left.IdealSheafData` with `Z.support ≠ ⊤`, such that `H¹(Z, 𝒪_Z)` is
nonzero. -/

