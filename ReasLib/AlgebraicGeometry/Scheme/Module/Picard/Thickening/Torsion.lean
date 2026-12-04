/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Picard pullback and torsion for thickenings

This module re-exports pullback on Picard groups, module torsion, and the theory of
thickenings. A thickening is a closed immersion surjective on points, and its
pullback on Picard groups sends a line bundle on the ambient scheme to its
restriction to the thickened scheme's closed subscheme.
-/

@[expose] public section

open CategoryTheory AddSubgroup
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsThickening

variable {X X' : Scheme.{u}} (i : X ⟶ X') [IsThickening i]

end AlgebraicGeometry.IsThickening
