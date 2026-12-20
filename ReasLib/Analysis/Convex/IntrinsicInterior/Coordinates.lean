/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean

/-!
# Relative-interior intersections in Euclidean coordinates

A set meets the relative interior of a second set in Euclidean space
exactly when a point of the first set in standard real coordinates has
its Euclidean representative in the relative interior of the second
set's image. The equivalence holds for arbitrary sets.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 20.
-/

public section

namespace EuclideanSpace

/-- A mixed relative-interior qualification can be witnessed in either the Euclidean space
or its standard real coordinates. The two sets need not be convex. -/
theorem nonempty_inter_relativeInterior_iff {n : ℕ} (s t : Set (Fin n → ℝ)) :
    (WithLp.ofLp ⁻¹' s ∩ euclideanRelativeInterior n (WithLp.ofLp ⁻¹' t)).Nonempty ↔
      ∃ x ∈ s, WithLp.toLp 2 x ∈ euclideanRelativeInterior n (WithLp.toLp 2 '' t) := by
  have himage : WithLp.toLp 2 '' t = WithLp.ofLp ⁻¹' t :=
    (WithLp.equiv 2 _).symm.image_eq_preimage_symm t
  rw [himage]
  constructor
  · rintro ⟨x, hx, hri⟩
    exact ⟨x.ofLp, hx, hri⟩
  · rintro ⟨x, hx, hri⟩
    exact ⟨WithLp.toLp 2 x, hx, hri⟩

end EuclideanSpace
