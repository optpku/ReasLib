/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.RelativeDualizingSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RelativeDualizing.CohenMacaulay
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein.CohenMacaulay
import StacksCheckRecall

/-!
# Relative dualizing sheaf of a Gorenstein family of curves

For a family of curves with Gorenstein fibres equidimensional of dimension 1,
the degree `-1` cohomology sheaf of a relative dualizing complex is an
invertible `𝒪_X`-module, and its formation commutes with arbitrary base change.
The canonical instance from Gorenstein to Cohen–Macaulay morphisms makes the
Cohen–Macaulay base-change theorem applicable to these families.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

universe u

/- Lemma 109.19.3: the relative dualizing sheaf of a Gorenstein family of
curves equidimensional of dimension 1 is invertible, and its formation
commutes with arbitrary base change. -/

/- Formation of the relative dualizing sheaf commutes with arbitrary base
change for Cohen–Macaulay families, hence for Gorenstein families. -/

