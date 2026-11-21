module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public section

noncomputable section

namespace FilterRegularization

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nullspace component of `fTrue` with respect to `K` is the orthogonal projection of `fTrue`
onto `K.ker`. -/
@[expose]
def nullspaceComponent (K : H →L[ℝ] F) (fTrue : H) : H :=
  K.ker.starProjection fTrue

/-- The nullspace component is the `K.ker`-projection `K.ker.starProjection fTrue`. -/
theorem nullspaceComponent_eq_starProjection (K : H →L[ℝ] F) (fTrue : H) :
    nullspaceComponent K fTrue = K.ker.starProjection fTrue := by
  rfl

/-- The nullspace component is the residual after subtracting from `fTrue` its orthogonal
projection onto the orthogonal complement of `K.ker`. -/
theorem nullspaceComponent_eq_sub_orthogonalProjection (K : H →L[ℝ] F) (fTrue : H) :
    nullspaceComponent K fTrue = fTrue - K.kerᗮ.starProjection fTrue := by
  -- Re-express the kernel projection using the standard orthogonal splitting.
  rw [nullspaceComponent_eq_starProjection]
  exact eq_sub_iff_add_eq.mpr (K.ker.starProjection_add_starProjection_orthogonal fTrue)

end FilterRegularization
