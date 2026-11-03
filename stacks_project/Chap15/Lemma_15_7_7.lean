/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Pullback.BaseChange.Descent
import StacksCheckRecall

/-!
# Lemma 15.7.7

For clauses (1)--(5), the hypothesis
`IsIso S.tensorPullbackComparison` expresses the source construction
`D' = D ×_C C'`.  Clause (6) supplies this hypothesis for a flat
`B'`-algebra, and clause (7) packages the construction as an equivalence of
the corresponding full subcategories.

@stack 08KQ
-/

@[stacks 08KQ "flat algebra object property"]
#check @SurjectiveRingPullbackSituation.flatAlgebraProperty

@[stacks 08KQ "category of flat algebras over the pullback"]
#check @SurjectiveRingPullbackSituation.FlatAlgebraCat

@[stacks 08KQ "category of componentwise-flat algebra systems"]
#check @SurjectiveRingPullbackSituation.FlatAlgebraSystemCat

