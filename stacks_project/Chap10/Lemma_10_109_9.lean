/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Projective.Dimension.ShortExact
import StacksCheckRecall

/-!
# Projective Dimension in Short Exact Sequences

@stack 065S
-/

@[expose] public section

universe u v

open CategoryTheory

section

variable {R : Type u} [Ring R] {S : ShortComplex (ModuleCat.{v} R)}

/- Lemma 10.109.9 (Stacks `065S`): let
`0 ⟶ M' ⟶ M ⟶ M'' ⟶ 0` be a short exact sequence of `R`-modules. The following three recalls
give the projective-dimension bounds for `M'`, `M`, and `M''`, respectively. -/

end
