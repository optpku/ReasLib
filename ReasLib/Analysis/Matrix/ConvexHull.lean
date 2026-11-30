module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import ReasLib.Analysis.Convex.StandardSimplex

@[expose] public section

open Matrix

section

variable {n l : ℕ}

/-- The convex hull of the columns of `A` is the image of the standard simplex `Δ_l` under the
linear map `v ↦ A *ᵥ v`. -/
public theorem convexHull_columns_eq_image_stdSimplex
    (A : Matrix (Fin n) (Fin l) ℝ) :
    convexHull ℝ (Set.range A.col) = A.mulVecLin '' standardSimplex ℝ (Fin l) := by
  calc
    convexHull ℝ (Set.range A.col)
        = convexHull ℝ (A.mulVecLin '' Set.range (fun i : Fin l ↦ Pi.single i 1)) := by
            congr 1
            ext x
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨Pi.single i 1, ⟨i, rfl⟩, by simp⟩
            · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, by simp⟩
    _ = A.mulVecLin '' convexHull ℝ (Set.range (fun i : Fin l ↦ Pi.single i 1)) := by
          rw [← LinearMap.image_convexHull]
    _ = A.mulVecLin '' standardSimplex ℝ (Fin l) := by
          rw [convexHull_range_single_eq_standardSimplex]

/-- A vector belongs to the convex hull of the columns of `A` exactly when it equals
`A *ᵥ v` for some point `v` of the standard simplex. -/
public theorem mem_convexHull_columns_iff_exists_stdSimplex
    {A : Matrix (Fin n) (Fin l) ℝ} {x : Fin n → ℝ} :
    x ∈ convexHull ℝ (Set.range A.col) ↔
      ∃ v : standardSimplex ℝ (Fin l), x = A *ᵥ (v : Fin l → ℝ) := by
  rw [convexHull_columns_eq_image_stdSimplex]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(v : Fin l → ℝ), v.2, rfl⟩

end

end
