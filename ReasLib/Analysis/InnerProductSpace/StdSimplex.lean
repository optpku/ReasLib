module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.PNat.Defs
public import ReasLib.Analysis.Seminorm.QuadraticDistance
public import ReasLib.Analysis.Convex.StandardSimplex

public section

namespace EuclideanSpace

variable (ι : Type*) [Fintype ι]

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space
is nonempty when the coordinate index type is nonempty. -/
theorem stdSimplex_nonempty [Nonempty ι] :
    (WithLp.toLp 2 '' (standardSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨WithLp.toLp 2 (Pi.single i 1), ?_⟩
  exact ⟨Pi.single i 1, single_mem_standardSimplex ℝ i, rfl⟩

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space is convex. -/
theorem stdSimplex_convex :
    Convex ℝ (WithLp.toLp 2 '' (standardSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)) := by
  show Convex ℝ
    (((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap) '' (standardSimplex ℝ ι))
  exact (convex_standardSimplex ℝ ι).linear_image
    ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap)

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space is closed. -/
theorem stdSimplex_isClosed :
    IsClosed (WithLp.toLp 2 '' (standardSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)) := by
  exact ((isCompact_standardSimplex ℝ ι).image
    (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : ι ↦ ℝ))).isClosed

end EuclideanSpace

/-- The canonical barycenter of the standard simplex with positive dimension `n`,
transported to Euclidean space by the inverse coordinate equivalence. -/
noncomputable abbrev EuclideanSpace.stdSimplexBarycenter (n : ℕ+) :
    EuclideanSpace ℝ (Fin (n : ℕ)) :=
  (EuclideanSpace.equiv (Fin (n : ℕ)) ℝ).symm
    (standardSimplex.barycenter : standardSimplex ℝ (Fin (n : ℕ)))

namespace EuclideanSpace

/-- The quadratic prox function on the standard simplex of positive dimension `n` is half
the squared Euclidean distance to its uniform barycenter. The inverse coordinate equivalence
views each simplex point in Euclidean space. -/
noncomputable abbrev stdSimplexQuadraticProx (n : ℕ+) :
    standardSimplex ℝ (Fin (n : ℕ)) → ℝ :=
  fun x ↦ quadraticDistanceTo (stdSimplexBarycenter n)
    ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ).symm x)

/-- Each coordinate of the standard simplex barycenter transported to Euclidean space is `1 / n`. -/
theorem stdSimplexBarycenter_apply (n : ℕ+) (i : Fin n) :
    (stdSimplexBarycenter n).ofLp i = (1 : ℝ) / n := by
  change (standardSimplex.barycenter : standardSimplex ℝ (Fin (n : ℕ))).val i = (1 : ℝ) / n
  simpa only [Fintype.card_fin, one_div] using
    (standardSimplex.barycenter_apply (𝕜 := ℝ) i)

/-- The quadratic prox function at a standard simplex point `x` is half the sum of the
squares of the coordinate differences `x i - 1 / n`. -/
theorem stdSimplexQuadraticProx_apply (n : ℕ+) (x : standardSimplex ℝ (Fin (n : ℕ))) :
    stdSimplexQuadraticProx n x =
      (1 / 2 : ℝ) * ∑ i : Fin n, (x i - (1 : ℝ) / n) ^ (2 : ℕ) := by
  rw [stdSimplexQuadraticProx, quadraticDistanceTo_apply, EuclideanSpace.real_norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  change (x i - (stdSimplexBarycenter n).ofLp i) ^ (2 : ℕ) =
    (x i - (1 : ℝ) / n) ^ (2 : ℕ)
  rw [stdSimplexBarycenter_apply]

end EuclideanSpace
