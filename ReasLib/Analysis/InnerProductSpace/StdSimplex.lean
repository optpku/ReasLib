module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

namespace EuclideanSpace

variable (ι : Type*) [Fintype ι]

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space
is nonempty when the coordinate index type is nonempty. -/
theorem stdSimplex_nonempty [Nonempty ι] :
    (WithLp.toLp 2 '' (stdSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨WithLp.toLp 2 (Pi.single i 1), ?_⟩
  exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, rfl⟩

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space is convex. -/
theorem stdSimplex_convex :
    Convex ℝ (WithLp.toLp 2 '' (stdSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)) := by
  show Convex ℝ
    (((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap) '' (stdSimplex ℝ ι))
  exact (convex_stdSimplex ℝ ι).linear_image
    ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap)

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space is closed. -/
theorem stdSimplex_isClosed :
    IsClosed (WithLp.toLp 2 '' (stdSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)) := by
  exact ((isCompact_stdSimplex ℝ ι).image
    (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : ι ↦ ℝ))).isClosed

end EuclideanSpace
