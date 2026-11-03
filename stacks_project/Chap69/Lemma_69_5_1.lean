/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Cohomology
import StacksCheckRecall

/-!
# Lemma 69.5.1

Filtered colimits of abelian étale sheaves commute with cohomology on a
quasi-compact quasi-separated algebraic space.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

/- Lemma 69.5.1: Let `S` be a scheme. Let `X` be an algebraic space over `S`.
If `X` is quasi-compact and quasi-separated, then for every filtered diagram
`ℱ` of abelian sheaves on `X_étale` and every `p : ℕ`, the canonical map
`colimit.post ℱ (Sheaf.functorH (smallEtaleTopology X) p)` is an isomorphism. -/

