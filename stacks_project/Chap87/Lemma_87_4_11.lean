/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.TensorProduct.CompletedRing.Ideal
import StacksCheckRecall

/-!
# Lemma 87.4.11

The topological closure of an extended ideal `IB` is the kernel of the canonical
map from `B` into the completed tensor product of `B` with `A ⧸ I` over `A`.
-/

@[expose] public section

universe u

open Algebra.TensorProduct

/- Lemma 87.4.11: If `algebraMap A B` is a continuous map of linearly topologized rings
and `I` is an ideal of `A`, then the topological closure of `I.map (algebraMap A B)`
equals the kernel of `Completed.includeLeft A B (A ⧸ I)`. -/

/- Membership in the topological closure of the extended ideal `I.map (algebraMap A B)`
is equivalent to vanishing under `Completed.includeLeft A B (A ⧸ I)`. -/

