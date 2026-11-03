/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Spectral.Clopen
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 59.82.3: if `Z` is a closed subset of a spectral space `X` and every trace
`Z ∩ closure ({x} : Set X)` is connected, then every decomposition of `Z` into two disjoint
relatively closed subsets extends to a decomposition of `X` into two disjoint closed subsets. -/

