/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group.BaseLocus
import StacksCheckRecall

/-!
# Maximal opens over which a group algebraic space is unramified or locally quasi-finite

A group algebraic space locally of finite type over `B` has a maximal open
subspace of `B` over which it is unramified, and a maximal open subspace of
`B` over which it is locally quasi-finite. Both commute with arbitrary base
change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj

noncomputable section

universe u

open AlgebraicGeometry.GroupAlgebraicSpace

/- Lemma 78.6.3 (1): the restriction to the unramified base locus is unramified. -/

/- Lemma 78.6.3 (2): the restriction to the locally quasi-finite base locus is
locally quasi-finite. -/

/- Lemma 78.6.3 (1): every open over which the group is unramified is contained
in the unramified base locus. -/

/- Lemma 78.6.3 (1): formation of the unramified base locus commutes with
arbitrary base change. -/

/- Lemma 78.6.3 (2): every open over which the group is locally quasi-finite is
contained in the locally quasi-finite base locus. -/

/- Lemma 78.6.3 (2): formation of the locally quasi-finite base locus commutes
with arbitrary base change. -/

