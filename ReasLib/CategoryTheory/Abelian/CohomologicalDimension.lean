/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Cover

/-!
# Cohomological-Dimension Functions

This file packages the categorical input used by dimension-lowering resolutions in an abelian
category.  The numerical function is kept separate from complex-level convergence conditions:
its zero locus supplies monomorphic replacements, while biproducts and short exact sequences
carry the two dimension estimates.
-/

@[expose] public section

open CategoryTheory.Limits
open scoped ZeroObject

universe v u

namespace CategoryTheory.CohomologicalDimension

open ObjectProperty

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The object property consisting of the objects on which `d` vanishes. -/
@[stacks 07K6]
def zeroLocus (d : A → WithTop ℕ) : ObjectProperty A :=
  fun X ↦ d X = 0

namespace ZeroLocus

end ZeroLocus

/-- 07K6 (Lemma 13.32.1): the categorical axioms on a cohomological-dimension function.

Every object embeds into the zero locus, binary biproducts satisfy the maximum estimate, and the
right term of a short exact sequence has dimension at most the maximum of the middle dimension
and the predecessor of the left dimension. -/
@[stacks 07K6]
class IsFunction (d : A → WithTop ℕ) : Prop where
  /-- Every object embeds monomorphically into an object of dimension zero. -/
  hasMonoEmbedding : HasMonoEmbedding (zeroLocus d)
  /-- The dimension of a binary biproduct is bounded by the maximum of the two dimensions. -/
  biprod_le_max (X Y : A) : d (X ⊞ Y) ≤ max (d X) (d Y)
  /-- The right-term estimate associated to a short exact sequence. -/
  shortExact_right_le_max {S : ShortComplex A} (hS : S.ShortExact) :
    d S.X₃ ≤ max (d S.X₁ - 1) (d S.X₂)

attribute [instance] IsFunction.hasMonoEmbedding

namespace IsFunction

variable {d : A → WithTop ℕ} [h_d : IsFunction d]

include h_d

end IsFunction

namespace ZeroLocus

end ZeroLocus

namespace IsFunction

variable {d : A → WithTop ℕ} [h_d : IsFunction d]

include h_d

end IsFunction

end CategoryTheory.CohomologicalDimension
