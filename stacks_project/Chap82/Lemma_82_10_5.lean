/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.FlatPullback.AssociatedCycle
import StacksCheckRecall

/-!
# Flat pullback of associated cycles

In Situation 82.2.1, for good `X`, `Y / B` and a flat morphism `f : X ⟶ Y` of
relative dimension `r`, inverse images of closed subspaces and pullbacks of
coherent modules increase `δ`-dimension by at most `r`, and their associated
cycles are compatible with flat pullback.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace.Hom

/- Lemma 82.10.5: Flat inverse images and coherent pullbacks satisfy the
shifted dimension bounds and associated-cycle identities. -/

