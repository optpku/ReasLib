/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.EtaleSmoothLocal
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 101.34.1 (1): for a morphism property `P` of algebraic spaces that is
étale-smooth local on the source-and-target, and a DM morphism `f : X ⟶ Y` of
algebraic stacks, `P` holds on the top arrow of every mixed étale-smooth
algebraic-space square (`forallEtaleSmoothComparison`) if and only if it holds
for some such square with surjective source atlas
(`existsSurjectiveEtaleSmoothSquare`). The left-hand side is
`hasEtaleSmoothLocalAtSourceAndTarget P f`, identified with the existence
predicate via `hasEtaleSmoothLocalAtSourceAndTarget_def`. -/

/- Lemma 101.34.1 (2): if `X` and `Y` are representable by algebraic spaces,
then the conditions of (1) are also equivalent to `P` on the morphism recovered
along explicit representation equivalences. -/

/- Lemma 101.34.1 (2): for the groupoid fibrations associated to algebraic
spaces, the conditions of (1) are equivalent to `P` on the evaluated morphism
of algebraic spaces. -/

/- Lemma 101.34.1 (3): if `P` is also preserved under any base change and fppf
local on the base (`IsLocalAtTarget` of `fppfPrecoverage`), then for morphisms
representable by algebraic spaces this is also equivalent to
`Groupoids.Hom.has P` in the sense of Properties of Stacks, Section 100.3. -/

