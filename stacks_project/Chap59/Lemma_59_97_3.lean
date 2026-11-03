/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ClosedPointSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 59.97.3 (1): if `K` is a separably closed field, `X` is a scheme of finite
type over `K`, and `F` is an abelian sheaf on `X.left.smallEtaleTopology` with
`abelianSheafSupport F ⊆ closedPoints X.left`, then
`IsZero ((Sheaf.functorH X.left.smallEtaleTopology q).obj F)` for every `q > 0`. -/

/- Lemma 59.97.3 (2): if `K` is a separably closed field, `X` is a scheme of finite
type over `K`, and `F` is an abelian sheaf on `X.left.smallEtaleTopology` with
`abelianSheafSupport F ⊆ closedPoints X.left`, then `F` is globally generated. -/

end
