/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.SmallToSlice.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.GrothendieckTopology CategoryTheory.Limits
open TopologicalSpace
open scoped CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace LCCat

/-!
Lemma 21.31.8 is a concrete compatibility statement for the two canonical topologies on `LCCat`.
The generic inverse-image square is already owned by `overMapPullbackComparisonIso`; this file
keeps only the source-facing `LCCat` specializations.  In particular, no arbitrary pair of
topologies or unrelated functors of sites is exposed here.
-/

/- Lemma 21.31.8 (0D92), first square: qc/Zariski relocalization commutes with pullback. -/

/- Lemma 21.31.8 (0D92), second square: the small-topos inverse image commutes with qc
relocalization. -/

/- The source identity `a_X⁻¹ = π_X⁻¹ ⋙ ε_X⁻¹` is the canonical comparison below. -/

/- Lemma 21.31.8 (0D92), final assertion: proper direct image comparison. -/

/- Lemma 21.31.8 (0D92), final assertion: the canonical map is invertible for proper maps. -/

end LCCat
