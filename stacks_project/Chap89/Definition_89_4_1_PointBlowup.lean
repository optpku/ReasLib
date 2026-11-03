/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.Point
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Pullback

/-!
# Blowing up a decent algebraic space at a closed point

A closed point of a decent algebraic space is represented by the residue-field
closed immersion `fromSpecResidueField`. The blowup at that point is the blowup
along the corresponding closed subspace.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

