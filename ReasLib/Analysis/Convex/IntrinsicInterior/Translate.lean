/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Translation and intrinsic interiors

In a topological affine space with continuous translations, a point
belongs to the intrinsic interior of a set exactly when its translate
belongs to the intrinsic interior of the translated set. The theorem
uses translation as a continuous affine equivalence.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 29.
-/

public section

/-- Translating both a set and its point preserves membership in the intrinsic
interior of the set. This holds in any affine space with continuous translations. -/
theorem vadd_mem_intrinsicInterior_image_iff (𝕜 : Type*) {V P : Type*}
    [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P]
    [TopologicalSpace P] [ContinuousConstVAdd V P] (a : V) (x : P) (C : Set P) :
    a +ᵥ x ∈ intrinsicInterior 𝕜 ((a +ᵥ ·) '' C) ↔ x ∈ intrinsicInterior 𝕜 C := by
  let e := ContinuousAffineEquiv.constVAdd 𝕜 P a
  change e x ∈ intrinsicInterior 𝕜 (e '' C) ↔ _
  rw [e.intrinsicInterior_image]
  exact e.injective.mem_set_image
