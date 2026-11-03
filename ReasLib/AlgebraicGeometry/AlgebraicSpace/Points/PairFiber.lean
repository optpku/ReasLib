/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback

/-!
# Fibres of points of algebraic spaces

A pair of morphisms of algebraic spaces determines, at a pair of points of the
targets, the set of points of the common source mapping to both.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Points

variable {S : Scheme.{u}} {W X Z : AlgebraicSpace S}

variable {Y : AlgebraicSpace S} {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}

end AlgebraicGeometry.AlgebraicSpace.Points
