/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.ZeroSection.Interchange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.ProperPushforward

/-!
# Commutativity of refined Gysin maps

The construction uses Chow groups of good algebraic spaces over a base with a
dimension function. Extension to more general geometric settings requires the
corresponding cycle and rational-equivalence theories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.DoubleZero

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

end AlgebraicGeometry.AlgebraicSpace.Hom
