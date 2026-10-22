module

public import ReasLib.Analysis.Matrix.ConvexHull

@[expose] public section

open Matrix

section

variable {n l : ℕ}

/- Text 13.3: the convex hull of the columns of `A` is the image of the standard simplex `Δ_l` under the
linear map `v ↦ A *ᵥ v`. -/
#check (convexHull_columns_eq_image_stdSimplex :
    ∀ (A : Matrix (Fin n) (Fin l) ℝ),
      convexHull ℝ (Set.range A.col) = A.mulVecLin '' stdSimplex ℝ (Fin l))

/- Text 13.3: if `A` is the matrix whose columns are `a₁, ..., a_l`, then
`x ∈ convexHull ℝ (Set.range A.col)` exactly when there exists a simplex point
`v : Δ_l = stdSimplex ℝ (Fin l)` such that `x = A *ᵥ v`. Equivalently, the quadratic problem over
the convex hull of the columns can be rewritten as the constrained problem with variables `(x, v)`,
constraint `x = A v`, and `v ∈ Δ_l`. -/
#check (mem_convexHull_columns_iff_exists_stdSimplex :
    ∀ {A : Matrix (Fin n) (Fin l) ℝ} {x : Fin n → ℝ},
      x ∈ convexHull ℝ (Set.range A.col) ↔
        ∃ v : stdSimplex ℝ (Fin l), x = A *ᵥ (v : Fin l → ℝ))

end

end
