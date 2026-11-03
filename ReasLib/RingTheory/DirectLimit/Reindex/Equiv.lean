/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Reindex.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation laws for reindexed ring direct limits

This leaf exposes generator formulas and underlying-hom formulas for the
reindexing equivalence.  It is independent from applications that only need
the core comparison maps.
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit.Reindex

variable {I : Type u} {J : Type v} [Preorder I] [Preorder J]
variable {G : I → Type w} [∀ i, CommRing (G i)]

end Ring.DirectLimit.Reindex
