/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.Henselian.Pair.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Products of pair Henselizations

This file owns the natural map from the Henselization of an intersection of ideals to the product
of their individual Henselizations.

@stack 0H7Q
-/

@[expose] public section

universe u v

noncomputable section

namespace RingPairCat

variable {A : Type u} [CommRing A]
variable {ι : Type v} [henselianPairInclusion.IsRightAdjoint]

/-- The natural map from the Henselization of `(⨅ i, I i)` to the product of the
Henselizations of the ideals `I i`. -/
@[stacks 0H7Q "natural product comparison for pair Henselization"]
def henselizationIntersectionToPi (I : ι → Ideal A) :
    henselizationRing (pairOfIdeal (⨅ j, I j)) →+*
      ∀ i : ι, henselizationRing (pairOfIdeal (I i)) :=
  RingHom.pi fun i ↦
    henselizationRingMap (pairOfIdealMap (⨅ j, I j) (I i) (iInf_le I i))

end RingPairCat
