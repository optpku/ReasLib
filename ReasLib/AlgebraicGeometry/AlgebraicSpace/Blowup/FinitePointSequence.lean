/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.RelativeProj
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.Admissible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Pullback

/-!
# Finite sequences of closed-point blowups of algebraic spaces

A finite composable sequence of ordinary blowups at closed points of decent
algebraic spaces, together with the composite morphism and the predicate that
every center lies over a specified subset of the initial space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace PointBlowupSequence

end PointBlowupSequence

end AlgebraicGeometry.AlgebraicSpace
