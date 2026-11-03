/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PointLike.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent.Singleton
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent.LocallySeparated
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

/- Remark 66.15.4 (1): Lemma 66.15.3 holds for decent algebraic spaces via
Decent Spaces, Lemma 68.12.8. -/

/- Remark 66.15.4 (2): a decent algebraic space with one point is a scheme. -/

/- Remark 66.15.4 (3): the preceding conclusions also apply when X is locally
separated because such an X is decent. -/

