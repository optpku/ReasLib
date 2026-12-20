/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Content ideals of module elements

The predicate is defined without a flatness assumption: leastness of an ideal
supporting an element makes sense for every module. Existence and stability
results that require flatness live in separate leaves.

@stack 0ASA
-/

universe u v

variable {A : Type u} {M : Type v}
variable [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- Definition 15.24.1, tag `0ASA`: `I` is a content ideal of `x` when it is
the least ideal whose multiple of the ambient module contains `x`.

The source introduces the notion for flat modules; the definition itself does
not use flatness, so the reusable owner is stated at the natural module level. -/
@[stacks 0ASA "content ideals of module elements"]
def IsContentIdeal (x : M) (I : Ideal A) : Prop :=
  IsLeast { J : Ideal A | x ∈ J • (⊤ : Submodule A M) } I

namespace IsContentIdeal

-- Proof strategy: unfold `IsContentIdeal`, `IsLeast`, and `lowerBounds`; membership in the set
-- comprehension reduces both clauses definitionally.

-- Proof strategy: take the membership component of `iff.mp hI`.

-- Proof strategy: apply the minimality component of `iff.mp hI` to `hx`.

-- Proof strategy: unfold `IsContentIdeal` in both hypotheses and apply `IsLeast.unique`.

end IsContentIdeal
