/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.Baire
import StacksCheckRecall

/-!
Lemma 15.36.3 (Baire category theorem) (0CQU): a complete linearly topologized abelian group with
a countable fundamental system of neighborhoods of zero satisfies the Baire category theorem.

@stack 0CQU
-/

@[expose] public section

open scoped Topology

universe u

section

variable {M : Type u} [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M]
  [IsLinearTopology ℤ M] [(nhds (0 : M)).IsCountablyGenerated]
  [@CompleteSpace M (IsTopologicalAddGroup.rightUniformSpace M)]
variable {U : ℕ+ → Set M}

/- Lemma 15.36.3 (Baire category theorem) (0CQU), with the source's linear-topology hypothesis. -/

/- Stronger reusable bridge used by the following open-mapping lemmas. -/

end
