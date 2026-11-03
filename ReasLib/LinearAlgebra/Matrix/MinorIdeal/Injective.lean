/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Rank
public import ReasLib.RingTheory.Depth

@[expose] public section

/-!
# Rank-minor criteria for injective coordinate maps

This leaf characterizes injectivity of a map between standard finite free
modules over a local ring through its exterior rank and rank-minor ideal.

@stack 00MX
-/

universe u

namespace LinearMap.RankMinorIdeal

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {m n : ℕ}

-- Proof strategy: for the forward implication, localize at a weakly associated prime of the
-- annihilator of the maximal-minor ideal, identify the localized map with the mapped coordinate
-- matrix, and use the preceding universal-injectivity criterion on the closed fiber to contradict
-- vanishing of all maximal minors.  Convert the resulting maximal-minor statement to
-- `exteriorRank` and `I(φ)`.  Conversely use Cramer's rule for maximal minors: each coordinate of
-- a kernel vector is annihilated by `I(φ)`, hence is zero by the annihilator hypothesis.

-- Proof strategy: rewrite with `injective_iff_fullRank_and_annihilator_eq_bot`; in a Noetherian
-- local ring prove `I.annihilator = ⊥ ↔ 1 ≤ I.depth R` using the associated-prime criterion for a
-- regular element and `Ideal.natCast_le_depth_self_iff` from
-- `ReasLib.RingTheory.Depth.RegularSequence`.

-- Proof strategy: combine `injective_iff_fullRank_and_one_le_depth` with the length-one case of
-- `Ideal.natCast_le_depth_self_iff`, which identifies `1 ≤ I.depth R` with either `I = ⊤` or a
-- one-element regular sequence, and unpack that sequence as an element `x ∈ I` with
-- `IsRegular x`.

end LinearMap.RankMinorIdeal
