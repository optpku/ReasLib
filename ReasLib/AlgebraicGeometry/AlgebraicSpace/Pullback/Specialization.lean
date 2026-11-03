/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-!
# Specializations in scheme-valued base changes

A specialization in a scheme over an algebraic space, together with a point of a
base change above its generic endpoint, determines a pointed cartesian diagram.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace SpecializationDiagram

end SpecializationDiagram

end AlgebraicGeometry.AlgebraicSpace
