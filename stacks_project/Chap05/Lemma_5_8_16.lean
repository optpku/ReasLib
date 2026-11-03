/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sober.Kolmogorov
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 5.8.16

The soberification and Kolmogorov-reflection APIs are owned by the corresponding
`ReasLib.Topology.IrreducibleCloseds.Soberification` and `ReasLib.Topology.Sober` leaves.
-/

universe u

open Set TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/- Lemma 5.8.16 (1): the point-closure map is universal for continuous maps into sober spaces. -/

/- Lemma 5.8.16 (2): inverse image along the point-closure map is bijective on opens. -/

/- Lemma 5.8.16 (3): the image is Kolmogorov by the inherited subtype instance. -/

/- Lemma 5.8.16 (4): the point-closure map into its range is universal for continuous maps into
Kolmogorov spaces. -/

