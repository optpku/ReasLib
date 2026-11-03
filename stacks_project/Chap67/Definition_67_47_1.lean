/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalMap.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalMap.Over
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Definition 67.47.1 (1): two morphisms from dense open subspaces of `X` into `Y` determine
the same rational map exactly when they agree on a further dense open of the intersection. -/

/- Definition 67.47.1 (2): a rational map from `X` to `Y` is an equivalence class of such
partial maps, so every rational map has a partial-map representative. -/

/- Definition 67.47.1 (3): given morphisms `X ⟶ B` and `Y ⟶ B`, a rational map from `X` to `Y`
is a `B`-rational map exactly when it has a partial-map representative that is a morphism over
`B`. -/

end AlgebraicGeometry.AlgebraicSpace
