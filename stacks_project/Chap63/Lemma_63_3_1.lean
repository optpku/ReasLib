/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProperSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/- Lemma 63.3.1: if `f : X ⟶ Y` is locally of finite type and `F` is an abelian sheaf
on `X_étale`, the rule sending `V` in `Y_étale` to the subgroup of
`(etaleDirectImage f).obj F` on `V`, identified with `F(X_V)`, consisting of
sections whose étale support in `X_V` is proper over `V`, is an abelian subsheaf
of `f_* F`. -/

end
