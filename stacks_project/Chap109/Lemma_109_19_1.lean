/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RelativeDualizing.CohenMacaulay
import StacksCheckRecall

/-!
# Relative dualizing complexes of Cohen–Macaulay families of curves

For a family of curves with Cohen–Macaulay fibres equidimensional of dimension
1, the relative dualizing complex is the shift of its degree `-1` cohomology
sheaf, and that sheaf is pseudo-coherent, flat over the base, and compatible
with arbitrary base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
open CategoryTheory.Limits

universe u

/- Lemma 109.19.1: the relative dualizing complex is its degree `-1`
cohomology sheaf shifted by `1`; this sheaf is pseudo-coherent, flat over
the base, and compatible with arbitrary base change. -/

