/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Sheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

universe u v w

/- Lemma 74.7.2: if `{T_i ⟶ T}` is an fpqc covering of algebraic spaces over a
scheme `S`, then for every algebraic space `B` over `S` the diagram
`Mor_S(T, B) → ∏ i, Mor_S(T_i, B) ⇉ ∏ i j, Mor_S(T_i ×_T T_j, B)` is an
equalizer. In particular, `yoneda.obj B` satisfies the sheaf condition for the
covering presieve. -/

