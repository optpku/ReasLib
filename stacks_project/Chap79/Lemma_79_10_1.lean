/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group.Representability

/-!
# Group algebraic spaces over fields after algebraic closure

A separated group algebraic space over a field becomes a scheme after base
change to the algebraic closure.
-/

@[expose] public section

universe u

open CategoryTheory

/- Lemma 79.10.1: Let `k` be a field with algebraic closure `AlgebraicClosure k`.
Let `G` be a group algebraic space over `k` which is separated. Then
`G_{AlgebraicClosure k}`, formed as
`baseChange (FieldExtension.specMap k (AlgebraicClosure k)) G.X.left`, is a
scheme. -/

