module

public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean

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
