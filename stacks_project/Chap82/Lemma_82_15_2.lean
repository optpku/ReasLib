/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.Localization
import StacksCheckRecall

/-!
# Exactness of the open-closed localization sequence of Chow groups

In the good setup of Situation 82.2.1, if two cycles become rationally
equivalent after restriction to an open subspace, their difference is
rationally equivalent to a cycle pushed forward from the reduced closed
complement. Equivalently the induced sequence of Chow groups is exact and
surjective onto `CH_k(U)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom

universe u

/- Lemma 82.15.2 (1): In Situation 82.2.1 let `X / B` be good. Let `U ⊂ X` be an
open subspace. Let `Y` be the reduced closed subspace of `X` with
`|Y| = |X| \ |U|` and denote `i : Y ⟶ X` the inclusion morphism. Let `k ∈ ℤ`.
If `α, β ∈ Z_k(X)` satisfy `α|_U ∼_rat β|_U`, then there exists a cycle
`γ ∈ Z_k(Y)` such that `α ∼_rat β + i_* γ`. Here `Y` is `U.reducedComplement`,
`i` is `Y.ι`, restriction to `U` is `Localization.openPullback`, and `i_*` is
`Localization.closedPushforward`. -/

/- Lemma 82.15.2 (2): In Situation 82.2.1 let `X / B` be good. Let `U ⊂ X` be an
open subspace. Let `Y` be the reduced closed subspace of `X` with
`|Y| = |X| \ |U|` and denote `i : Y ⟶ X` the inclusion morphism. For every
`k ∈ ℤ` the sequence `CH_k(Y) ⟶ CH_k(X) ⟶ CH_k(U) ⟶ 0` given by `i_*` then
`j^*` is an exact complex of abelian groups. Here `Y` is `U.reducedComplement`,
`i` is `Y.ι`, `j` is `U.ι`, and `CH_k` is `chowGroup` of the structure morphism
to `B`. -/

