/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Uniform boundedness for real-linear maps

The Banach–Steinhaus theorem is specialized to continuous real-linear maps from a Banach
space to a normed space. If the norms of the images of each fixed vector are bounded
over the family, then a single bound controls the operator norms of all its members.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapter 2.
-/

public section

universe u v w

namespace ContinuousLinearMap

/-- The uniform boundedness principle for continuous real-linear maps: a pointwise bounded
family of maps from a real Banach space to a real normed space is uniformly bounded in
operator norm. -/
theorem uniformBoundedness_real {ι : Type u} {𝓧 : Type v} {𝓨 : Type w}
    [NormedAddCommGroup 𝓧] [NormedSpace ℝ 𝓧] [CompleteSpace 𝓧]
    [NormedAddCommGroup 𝓨] [NormedSpace ℝ 𝓨] {T : ι → 𝓧 →L[ℝ] 𝓨}
    (hT : ∀ x : 𝓧, ∃ C : ℝ, ∀ i : ι, ‖T i x‖ ≤ C) :
    ∃ C : ℝ, ∀ i : ι, ‖T i‖ ≤ C := by
  exact _root_.banach_steinhaus hT

end ContinuousLinearMap
