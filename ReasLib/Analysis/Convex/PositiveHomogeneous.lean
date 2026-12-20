/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Positive homogeneity

A map between types with real scalar actions is positively homogeneous if it commutes
with multiplication by every strictly positive real scalar. The predicate
`PositivelyHomogeneous` and its evaluation lemma require only the scalar actions.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 1.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 4.
-/

public section

universe u v

/-- An operator between real scalar-action spaces is positively homogeneous when it commutes with
scalar multiplication by every positive real scalar. -/
@[expose] def PositivelyHomogeneous {X : Type u} {Y : Type v} [SMul ℝ X] [SMul ℝ Y] (T : X → Y) : Prop :=
  ∀ (x : X) (a : ℝ), 0 < a → T (a • x) = a • T x

namespace PositivelyHomogeneous

variable {X : Type u} {Y : Type v} [SMul ℝ X] [SMul ℝ Y] {T : X → Y}

/-- A positively homogeneous operator maps a positive scalar multiple to the corresponding
scalar multiple of the image. -/
theorem map_smul_of_pos (hT : PositivelyHomogeneous T) {a : ℝ} (ha : 0 < a) (x : X) :
    T (a • x) = a • T x :=
  hT x a ha

end PositivelyHomogeneous
