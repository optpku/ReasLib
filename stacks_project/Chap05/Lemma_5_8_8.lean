/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sober.OpenCover
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 5.8.8

Cover-local sober-space API is owned by `ReasLib.Topology.Sober.OpenCover`.
-/

/- Lemma 5.8.8 (1): the Kolmogorov property is local on locally closed covers. -/

/- Lemma 5.8.8 (2): quasi-sobriety is local on open covers in Mathlib. -/
@[stacks 06N9 "quasi-sober spaces are local on open covers"]
#check @TopologicalSpace.IsOpenCover.quasiSober_iff_forall

/- Lemma 5.8.8 (3): the Kolmogorov component is local on open covers. -/

/- Lemma 5.8.8 (3): sobriety is local on open covers. -/

