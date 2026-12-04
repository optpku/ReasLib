/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Data.EReal.Function

/-!
# Lower semicontinuous convex envelopes

The lower semicontinuous convex envelope is the greatest lower semicontinuous convex minorant
of an extended-real-valued function. On a complete real inner product space, its real-height
epigraph is the closed convex hull of the original epigraph. For a proper convex function
with an open effective domain and continuous values there, the envelope agrees with the
function on that domain and uses the liminf from within the domain on its boundary.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 9.
-/

@[expose] public section

universe u

namespace ERealFunction

variable {H : Type u} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]

/-- The lower semicontinuous minorants of an extended-real-valued function with convex
real-height epigraphs. -/
def lowerSemicontinuousConvexMinorants (f : H → EReal) : Set (H → EReal) :=
  {g | LowerSemicontinuous g ∧ Convex ℝ (realEpigraph g) ∧ g ≤ f}

/-- A function is a lower semicontinuous convex minorant of `f` exactly when it is lower
semicontinuous, has a convex real-height epigraph, and is pointwise dominated by `f`. -/
-- Proof sketch: unfold `lowerSemicontinuousConvexMinorants`; membership in the defining set is
-- exactly the displayed conjunction.
theorem mem_lowerSemicontinuousConvexMinorants_iff (f g : H → EReal) :
    g ∈ lowerSemicontinuousConvexMinorants f ↔
      LowerSemicontinuous g ∧ Convex ℝ (realEpigraph g) ∧ g ≤ f := by
  -- Unfolding the defining set shows that membership is exactly the displayed conjunction.
  rfl

/-- The lower semicontinuous convex envelope of `f` is the supremum, in the
function lattice, of all lower semicontinuous convex minorants of `f`. -/
noncomputable def lowerSemicontinuousConvexEnvelope (f : H → EReal) : H → EReal :=
  sSup (lowerSemicontinuousConvexMinorants f)

/-- The lower semicontinuous convex envelope is computed pointwise as the supremum of the values of
all lower semicontinuous convex minorants of `f` at that point. -/
-- Proof sketch: rewrite the function-lattice supremum pointwise using
-- `sSup_apply_eq_sSup_image`.
theorem lowerSemicontinuousConvexEnvelope_apply (f : H → EReal) (x : H) :
    lowerSemicontinuousConvexEnvelope f x =
      sSup ((fun g : H → EReal ↦ g x) '' lowerSemicontinuousConvexMinorants f) := by
  -- Evaluate the supremum in the function lattice at `x` and rewrite it as a supremum of values.
  change sSup (lowerSemicontinuousConvexMinorants f) x =
    sSup ((fun g : H → EReal ↦ g x) '' lowerSemicontinuousConvexMinorants f)
  exact sSup_apply_eq_sSup_image

end ERealFunction
