module

public import ReasLib.Analysis.Convex.SupportFunction.Subgradient
public import ReasLib.LinearAlgebra.Matrix.Dual.Adjoint

public section

namespace SupportFunction

/-- For nonempty closed convex coordinate sets `C` and `D`, the paired support subgradient
conditions at `A.coordinateAdjoint u` and `-u` are equivalent to `x` maximizing the adjoint
pairing on `C` and `A x` minimizing the pairing with `u` on `D`. -/
theorem homogeneous_subgradient_iff_support_extrema {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (C : Set (Fin n → ℝ)) (D : Set (Fin m → ℝ))
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hDne : D.Nonempty) (hDclosed : IsClosed D) (hDconv : Convex ℝ D)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (IsEuclideanSubgradientAt (coordinate C) (A.coordinateAdjoint u) x ∧
      IsEuclideanSubgradientAt (coordinate D) (-u) (A x)) ↔
      (x ∈ C ∧ ∀ z ∈ C, dotProduct z (A.coordinateAdjoint u) ≤
        dotProduct x (A.coordinateAdjoint u)) ∧
      (A x ∈ D ∧ ∀ z ∈ D, dotProduct (A x) u ≤ dotProduct z u) := by
  rw [coordinate_subgradient_iff_isMax C hCne hCclosed hCconv,
    coordinate_subgradient_iff_isMax D hDne hDclosed hDconv]
  simp only [dotProduct_neg]
  constructor
  · rintro ⟨hC, hDmem, hDmax⟩
    exact ⟨hC, hDmem, fun z hz => neg_le_neg_iff.mp (hDmax z hz)⟩
  · rintro ⟨hC, hDmem, hDmin⟩
    exact ⟨hC, hDmem, fun z hz => neg_le_neg_iff.mpr (hDmin z hz)⟩

end SupportFunction
