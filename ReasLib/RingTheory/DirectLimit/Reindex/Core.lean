/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.DirectLimit.Reindex
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Core maps for reindexed ring direct limits

An explicit order isomorphism gives canonical maps between the original and
reindexed direct limits.  This leaf owns those maps, their compatibility
conditions, and the resulting ring equivalence.
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit.Reindex

variable {I : Type u} {J : Type v} [Preorder I] [Preorder J]
variable {G : I → Type w} [∀ i, CommRing (G i)]

/-- The canonical stage equivalence used when a source index is written as
`e (e.symm i)`. -/
noncomputable def stageEquiv (e : J ≃o I) (i : I) :
    G i ≃+* G (e (e.symm i)) :=
  (RingEquiv.cast (e.apply_symm_apply i)).symm

end Ring.DirectLimit.Reindex
