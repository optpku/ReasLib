/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Purity.Descent
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 77.3.4: In Situation 77.2.1, purity and universal purity above a point
descend along a morphism of pointed algebraic spaces that is flat at the source point. -/

/- Lemma 77.3.4 (2): Universal purity descends along the same pointed flat base change. -/

