/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Truncation replacements from eventual homology vanishing

These statements expose the canonical lower, upper, and two-sided truncation maps as the reusable
replacement API.  The support bounds remain ordinary propositions in the conclusions; proof users
may feed them to Mathlib's `quasiIso_*_iff` theorems without rebuilding local instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Truncation

namespace GE

end GE

namespace LE

end LE

namespace Bounded

/-- The canonical two-sided truncation square is a bounded replacement of `K` between `a`
and `b`.

All four maps are canonical truncation maps, so this predicate records only their mathematical
properties and introduces no chosen data. -/
@[stacks 05RV "two-sided truncation replacement square"]
structure IsReplacement (K : CochainComplex C ℤ) (a b : ℤ) : Prop where
  /-- The lower bound does not exceed the upper bound. -/
  bounds : a ≤ b
  /-- The projection to the lower truncation is a quasi-isomorphism. -/
  toGEQuasiIso : QuasiIso (K.πTruncGE a)
  /-- The inclusion from the upper truncation is a quasi-isomorphism. -/
  fromLEQuasiIso : QuasiIso (K.ιTruncLE b)
  /-- The projection from the upper truncation to the two-sided truncation is a
  quasi-isomorphism. -/
  leToBoundedQuasiIso : QuasiIso ((K.truncLE b).πTruncGE a)
  /-- The comparison from the two-sided truncation to the lower truncation is a
  quasi-isomorphism. -/
  boundedToGEQuasiIso : QuasiIso (truncGEMap (K.ιTruncLE b) a)
  /-- The canonical truncation square commutes. -/
  commSq : CommSq ((K.truncLE b).πTruncGE a) (K.ιTruncLE b)
    (truncGEMap (K.ιTruncLE b) a) (K.πTruncGE a)
  /-- The two-sided truncation is strictly supported in degrees at least `a`. -/
  boundedGE : ((K.truncLE b).truncGE a).IsStrictlyGE a
  /-- The two-sided truncation is strictly supported in degrees at most `b`. -/
  boundedLE : ((K.truncLE b).truncGE a).IsStrictlyLE b

/-- Construct a bounded truncation replacement from its eight componentwise conditions. -/
@[stacks 05RV "two-sided truncation replacement square"]
def IsReplacement.ofConditions (K : CochainComplex C ℤ) (a b : ℤ)
    (h : a ≤ b ∧
      QuasiIso (K.πTruncGE a) ∧
      QuasiIso (K.ιTruncLE b) ∧
      QuasiIso ((K.truncLE b).πTruncGE a) ∧
      QuasiIso (truncGEMap (K.ιTruncLE b) a) ∧
      CommSq ((K.truncLE b).πTruncGE a) (K.ιTruncLE b)
        (truncGEMap (K.ιTruncLE b) a) (K.πTruncGE a) ∧
      ((K.truncLE b).truncGE a).IsStrictlyGE a ∧
      ((K.truncLE b).truncGE a).IsStrictlyLE b) :
    IsReplacement K a b :=
  { bounds := h.1
    toGEQuasiIso := h.2.1
    fromLEQuasiIso := h.2.2.1
    leToBoundedQuasiIso := h.2.2.2.1
    boundedToGEQuasiIso := h.2.2.2.2.1
    commSq := h.2.2.2.2.2.1
    boundedGE := h.2.2.2.2.2.2.1
    boundedLE := h.2.2.2.2.2.2.2 }

end Bounded

end Truncation

end CochainComplex
