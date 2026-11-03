/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.Normalized
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Regular
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral.FiniteComponents

/-!
# Sequences of normalized blowups and resolution of surfaces

A two-dimensional Noetherian integral algebraic space has a resolution by
normalized blowups when its canonical normalization is followed by a finite
sequence of normalized point blowups, every stage is proper over the original
space, and the terminal space is regular.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace NormalizedBlowupSequence

end NormalizedBlowupSequence

end AlgebraicGeometry.AlgebraicSpace
