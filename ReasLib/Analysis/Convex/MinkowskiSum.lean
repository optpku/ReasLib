/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Topology.Algebra.Group.Pointwise
import ReasLib.Analysis.Convex.WeakClosed
import ReasLib.Analysis.InnerProductSpace.WeakTopology

/-!
# Closed Minkowski sums in Hilbert space

The Minkowski sum of two norm-closed convex subsets of a real Hilbert space
is norm-closed when one summand is bounded. The proof uses weak closedness of
closed convex sets and weak compactness of the bounded summand.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2017), Chapter 3.
-/

public section

open scoped Pointwise

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Minkowski sum of two norm-closed convex subsets of a real Hilbert space is
norm-closed if the right summand is norm-bounded. -/
theorem IsClosed.add_of_convex_of_isBounded {C D : Set E} (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (hD_closed : IsClosed D) (hD_convex : Convex ℝ D)
    (hD_bounded : Bornology.IsBounded D) : IsClosed (C + D) := by
  have hC_weak := (isClosed_iff_weak_image_isClosed_of_convex hC_convex).mp hC_closed
  have hD_weak := (isClosed_iff_weak_image_isClosed_of_convex hD_convex).mp hD_closed
  have hD_compact :=
    weaklyCompact_iff_weaklyClosed_and_bounded.mpr ⟨hD_weak, hD_bounded⟩
  apply (isClosed_iff_weak_image_isClosed_of_convex (hC_convex.add hD_convex)).mpr
  rw [Set.image_add (toWeakSpace ℝ E)]
  exact hC_weak.add_right_of_isCompact hD_compact
