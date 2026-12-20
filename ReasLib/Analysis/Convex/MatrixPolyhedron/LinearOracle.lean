/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.WellDescribed
public import ReasLib.Complexity.QuerySolver
public import ReasLib.InformationTheory.EncodingSize
import ReasLib.Analysis.Convex.FiniteCombination
import ReasLib.Geometry.Convex.Cone.Hull

/-!
# Linear optimization and separation for well-described polyhedra

A rational separation query certifies membership or supplies a valid inequality
strictly violated by the query point. A rational linear optimization query
certifies emptiness, unboundedness, or attainment at a rational optimizer with its
exact objective value.

For well-described polyhedra, rational inequality and vertex–ray presentations
supply separation and optimization answers, respectively. The equivalence of
polynomial-time solver existence uses the recorded-runtime model, in which the
constructed solvers record zero runtime.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 7.5.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

variable {n : ℕ}

/-- A rational separating inequality valid on all of `P` and strictly violated by the rational
query point `y`. -/
structure LinearSeparationCertificate (P : Set (Fin n → ℝ)) (y : Fin n → ℚ) where
  normal : Fin n → ℚ
  offset : ℚ
  valid (x : Fin n → ℝ) :
    x ∈ P → (∑ i, (normal i : ℝ) * x i) ≤ (offset : ℝ)
  separates :
    (offset : ℝ) < ∑ i, (normal i : ℝ) * (y i : ℝ)

/-- A separation answer certifies membership of the rational query point `y` in `P`
or gives a rational separating inequality. -/
inductive LinearSeparationAnswer (P : Set (Fin n → ℝ)) (y : Fin n → ℚ) where
  | inside (hmem : (fun i ↦ (y i : ℝ)) ∈ P)
  | separated (certificate : LinearSeparationCertificate P y)

/-- A polynomial-time separation solver for `P` answers each rational query point either by
certifying membership or by returning a separating inequality. Its recorded runtime is bounded
by a polynomial in the query encoding size. -/
abbrev LinearSeparationSolver (P : Set (Fin n → ℝ)) :=
  PolynomialTimeQuerySolver
    (Fin n → ℚ)
    (LinearSeparationAnswer P)
    EncodingSize.rationalVector

/-- The separation problem for `P` is polynomial-time solvable when `P` admits a polynomial-time
separation solver on rational query points. -/
abbrev HasPolynomialTimeSeparationProblem (P : Set (Fin n → ℝ)) : Prop :=
  Nonempty (LinearSeparationSolver P)

/-- Polynomial-time separation for `P` is equivalent to inhabitation of its separation
solver type. -/
theorem hasPolynomialTimeSeparationProblem_iff
    (P : Set (Fin n → ℝ)) :
    HasPolynomialTimeSeparationProblem P ↔ Nonempty (LinearSeparationSolver P) := by
  rfl

/-- An answer to the rational linear objective `c` over `P` certifies emptiness,
unboundedness against every rational threshold, or a rational feasible optimizer
with its exact objective value. -/
inductive LinearOptimizationAnswer (P : Set (Fin n → ℝ)) (c : Fin n → ℚ) where
  | infeasible (hP : P = ∅)
  | unbounded
      (hunbounded :
        ∀ M : ℚ, ∃ x : Fin n → ℝ, x ∈ P ∧ (M : ℝ) ≤ ∑ i, (c i : ℝ) * x i)
  | optimum (x : Fin n → ℚ) (value : ℚ)
      (hx : (fun i ↦ (x i : ℝ)) ∈ P)
      (hvalue : (value : ℝ) = ∑ i, (c i : ℝ) * (x i : ℝ))
      (hoptimal :
        ∀ y : Fin n → ℝ, y ∈ P → ∑ i, (c i : ℝ) * y i ≤ (value : ℝ))

/-- A polynomial-time optimization solver for `P` answers each rational linear objective by
returning infeasibility, unboundedness, or a rational optimal solution, together with a
polynomial bound on recorded runtime in the objective encoding size. -/
abbrev LinearOptimizationSolver (P : Set (Fin n → ℝ)) :=
  PolynomialTimeQuerySolver
    (Fin n → ℚ)
    (LinearOptimizationAnswer P)
    EncodingSize.rationalVector

/-- The optimization problem for `P` is polynomial-time solvable when `P` admits a polynomial-time
optimization solver for rational linear objectives. -/
abbrev HasPolynomialTimeOptimizationProblem (P : Set (Fin n → ℝ)) : Prop :=
  Nonempty (LinearOptimizationSolver P)

/-- Polynomial-time optimization for `P` is equivalent to inhabitation of its optimization
solver type. -/
theorem hasPolynomialTimeOptimizationProblem_iff
    (P : Set (Fin n → ℝ)) :
    HasPolynomialTimeOptimizationProblem P ↔ Nonempty (LinearOptimizationSolver P) := by
  rfl

variable {P : Set (Fin n → ℝ)} {L : ℕ}

/-- A strictly violated row of a rational inequality presentation of `P` supplies a
separating inequality with the stored row as its normal and the stored right-hand side as its
offset. -/
def LinearSeparationCertificate.ofViolatedRow
    (hP : WellDescribedPolyhedron P L) (y : Fin n → ℚ) (i : Fin hP.rows)
    (hviolation : (hP.rhs i : ℝ) < ∑ j, (hP.matrix i j : ℝ) * (y j : ℝ)) :
    LinearSeparationCertificate P y where
  normal := hP.matrix i
  offset := hP.rhs i
  valid x hx := by
    have hxRows := (WellDescribedPolyhedron.mem_iff hP x).mp hx
    simpa [Matrix.mulVec, dotProduct] using hxRows i
  separates := hviolation

/-- Every listed ray belongs to the finitely generated cone it spans. -/
private lemma listedRay_mem_finitelyGeneratedCone
    {t : ℕ} (rays : Fin t → Fin n → ℝ) (i : Fin t) :
    rays i ∈ Conic.finitelyGeneratedCone (R := ℝ) rays :=
  PointedCone.subset_hull (Set.mem_range_self i)

/-- The zero vector belongs to every finitely generated cone. -/
private lemma zero_mem_finitelyGeneratedCone
    {t : ℕ} (rays : Fin t → Fin n → ℝ) :
    (0 : Fin n → ℝ) ∈ Conic.finitelyGeneratedCone (R := ℝ) rays :=
  (PointedCone.hull ℝ (Set.range rays)).zero_mem

/-- Every listed vertex of a `convexHull + cone` representation is a
feasible point of the represented polyhedron. -/
private lemma listedVertex_mem_polyhedron
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)))
    (i : Fin k) :
    (fun j ↦ (vertices i j : ℝ)) ∈ P := by
  -- A listed vertex lies in the convex-hull part, and the cone contributes `0`.
  rw [hrepr]
  refine Set.mem_add.mpr ⟨fun j ↦ (vertices i j : ℝ), ?_, 0, ?_, by simp⟩
  · exact
      (show
        Set.range (fun i ↦ fun j ↦ (vertices i j : ℝ)) ⊆
          convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) from
        subset_convexHull ℝ (s := Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)))
        (Set.mem_range_self i)
  · exact zero_mem_finitelyGeneratedCone (fun j ↦ fun l ↦ (rays j l : ℝ))

/-- If all listed rays are nonpositive for the objective, then every
feasible point is bounded above by a maximizing listed vertex. -/
private lemma objectiveLeMaxVertexOfNonpositiveRays
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)))
    (c : Fin n → ℚ)
    (iMax : Fin k)
    (hmax :
      ∀ i : Fin k,
        (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices i j : ℝ)) ≤
          (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)))
    (hrays_nonpos :
      ∀ i : Fin t,
        (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (rays i j : ℝ)) ≤ 0)
    {x : Fin n → ℝ}
    (hx : x ∈ P) :
    (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤
      (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) := by
  -- Decompose `x` into its convex-hull and cone parts, then bound each contribution separately.
  have hxrepr :
      x ∈
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)) := by
    simpa [hrepr] using hx
  rcases Set.mem_add.mp hxrepr with ⟨y, hy, z, hz, rfl⟩
  rcases mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hy with
    ⟨lam, hlam_nonneg, hlam_sum, hyrepr⟩
  rcases PointedCone.mem_hull_range_iff_exists_nonneg_sum.mp hz with ⟨μ, hμ_nonneg, hzrepr⟩
  have hyBound :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤
        (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) := by
    calc
      (fun j ↦ (c j : ℝ)) ⬝ᵥ y
          = ∑ i, lam i * ((fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices i j : ℝ))) := by
              rw [hyrepr]
              simp [dotProduct_sum, dotProduct_smul]
      _ ≤ ∑ i, lam i * ((fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ))) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact mul_le_mul_of_nonneg_left (hmax i) (hlam_nonneg i)
      _ = (∑ i, lam i) *
            ((fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ))) := by
            rw [Finset.sum_mul]
      _ = (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) := by
            simp [hlam_sum]
  have hzBound :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ z ≤ 0 := by
    calc
      (fun j ↦ (c j : ℝ)) ⬝ᵥ z
          = ∑ i, μ i * ((fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (rays i j : ℝ))) := by
              rw [hzrepr]
              simp [dotProduct_sum, dotProduct_smul]
      _ ≤ ∑ i, μ i * 0 := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact mul_le_mul_of_nonneg_left (hrays_nonpos i) (hμ_nonneg i)
      _ = 0 := by simp
  have hxy :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ (y + z) =
        (fun j ↦ (c j : ℝ)) ⬝ᵥ y + (fun j ↦ (c j : ℝ)) ⬝ᵥ z := by
    simp [dotProduct_add]
  calc
    (fun j ↦ (c j : ℝ)) ⬝ᵥ (y + z)
        = (fun j ↦ (c j : ℝ)) ⬝ᵥ y + (fun j ↦ (c j : ℝ)) ⬝ᵥ z := hxy
    _ ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) + 0 := by
          exact add_le_add hyBound hzBound
    _ = (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) := by ring

/-- Any nonempty `convexHull + cone` representation must list at least
one vertex. -/
private lemma nonemptyVertexIndexOfRepresentation
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)))
    {x : Fin n → ℝ}
    (hx : x ∈ P) :
    Nonempty (Fin k) := by
  -- A feasible point yields barycentric weights summing to `1`, so the vertex index type cannot
  -- be empty.
  by_cases hk : k = 0
  · have hxrepr :
      x ∈
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)) := by
      simpa [hrepr] using hx
    rcases Set.mem_add.mp hxrepr with ⟨y, hy, _z, _hz, rfl⟩
    rcases mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hy with
      ⟨lam, _hlam_nonneg, hlam_sum, _hyrepr⟩
    subst hk
    simp at hlam_sum
  · exact ⟨⟨0, Nat.pos_iff_ne_zero.mpr hk⟩⟩

/-- Adding a nonnegative multiple of a listed ray preserves feasibility
for a `convexHull + cone` representation. -/
private lemma feasibleAddSmulListedRay
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)))
    {x : Fin n → ℝ}
    (hx : x ∈ P)
    (i : Fin t)
    {a : ℝ}
    (ha : 0 ≤ a) :
    x + a • (fun j ↦ (rays i j : ℝ)) ∈ P := by
  -- Keep the convex-hull part fixed and absorb the extra ray inside the finitely generated cone.
  have hxrepr :
      x ∈
        convexHull ℝ (Set.range fun j ↦ fun l ↦ (vertices j l : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun j ↦ fun l ↦ (rays j l : ℝ)) := by
    simpa [hrepr] using hx
  rcases Set.mem_add.mp hxrepr with ⟨y, hy, z, hz, hsum⟩
  rw [hrepr]
  refine Set.mem_add.mpr ?_
  refine ⟨y, hy, z + a • (fun j ↦ (rays i j : ℝ)), ?_, ?_⟩
  · let raysR : Fin t → Fin n → ℝ := fun j l ↦ (rays j l : ℝ)
    let cone := PointedCone.hull ℝ (Set.range raysR)
    exact cone.add_mem hz (cone.smul_mem ha (listedRay_mem_finitelyGeneratedCone raysR i))
  · calc
      y + (z + a • (fun j ↦ (rays i j : ℝ))) = (y + z) + a • (fun j ↦ (rays i j : ℝ)) := by
        simp [add_assoc]
      _ = x + a • (fun j ↦ (rays i j : ℝ)) := by rw [hsum]

/-- A listed ray with strictly positive objective value certifies that
the represented optimization problem is unbounded. -/
private lemma unboundedAnswerOfPositiveRay
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun j ↦ fun l ↦ (vertices j l : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun j ↦ fun l ↦ (rays j l : ℝ)))
    (c : Fin n → ℚ)
    {x0 : Fin n → ℝ}
    (hx0 : x0 ∈ P)
    (i : Fin t)
    (hpositive :
      0 < (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (rays i j : ℝ))) :
    Nonempty (LinearOptimizationAnswer P c) := by
  -- A strictly improving feasible ray lets the objective exceed any prescribed bound.
  refine ⟨LinearOptimizationAnswer.unbounded ?_⟩
  intro M
  let obj : (Fin n → ℝ) → ℝ := fun x ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x
  let rayObj : ℝ := obj (fun j ↦ (rays i j : ℝ))
  let a : ℝ := max 0 (((M : ℝ) - obj x0) / rayObj)
  refine ⟨x0 + a • (fun j ↦ (rays i j : ℝ)), ?_, ?_⟩
  · -- Feasibility is preserved because the listed ray stays in the recession cone part.
    exact feasibleAddSmulListedRay vertices rays hrepr hx0 i (le_max_left 0 _)
  · have hrayObj : 0 < rayObj := by
      simpa [rayObj, obj] using hpositive
    have hscale :
        (M : ℝ) - obj x0 ≤ a * rayObj := by
      exact (div_le_iff₀ hrayObj).mp (le_max_right 0 _)
    have hobj :
        obj (x0 + a • (fun j ↦ (rays i j : ℝ))) =
          obj x0 + a * rayObj := by
      simp [obj, rayObj, dotProduct_add, dotProduct_smul, mul_comm]
    have hbound :
        (M : ℝ) ≤ obj x0 + a * rayObj := by
      linarith
    calc
      (M : ℝ) ≤ obj x0 + a * rayObj := hbound
      _ = obj (x0 + a • (fun j ↦ (rays i j : ℝ))) := by rw [hobj]
      _ = ∑ j, (c j : ℝ) * (x0 + a • (fun j ↦ (rays i j : ℝ))) j := by
            simp [obj, dotProduct]

/-- A finite rational vertex–ray presentation admits an optimization answer for every rational
linear objective. -/
lemma linearOptimizationAnswerOfVrepresentation
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)))
    (c : Fin n → ℚ) :
    Nonempty (LinearOptimizationAnswer P c) := by
  classical
  -- Split into infeasible, unbounded, and bounded-max-vertex cases.
  by_cases hEmpty : P = ∅
  · exact ⟨LinearOptimizationAnswer.infeasible hEmpty⟩
  · have hNonempty : P.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
    obtain ⟨x0, hx0⟩ := hNonempty
    by_cases hPositive :
        ∃ i : Fin t, 0 < (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (rays i j : ℝ))
    · obtain ⟨i, hi⟩ := hPositive
      exact unboundedAnswerOfPositiveRay vertices rays hrepr c hx0 i hi
    · have hrays_nonpos :
          ∀ i : Fin t,
            (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (rays i j : ℝ)) ≤ 0 := by
        intro i
        exact le_of_not_gt (fun hi ↦ hPositive ⟨i, hi⟩)
      have hnonemptyVertices :=
        nonemptyVertexIndexOfRepresentation vertices rays hrepr hx0
      let i0 : Fin k := Classical.choice hnonemptyVertices
      have huniv_nonempty : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i0, by simp⟩
      let vertexObj : Fin k → ℝ :=
        fun i ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices i j : ℝ))
      obtain ⟨iMax, _hiMaxMem, hmax⟩ :=
        (Finset.univ : Finset (Fin k)).exists_max_image vertexObj huniv_nonempty
      have hvertex_max :
          ∀ i : Fin k, vertexObj i ≤ vertexObj iMax := by
        intro i
        exact hmax i (by simp)
      refine
        ⟨LinearOptimizationAnswer.optimum
          (vertices iMax)
          (∑ j, c j * vertices iMax j)
          ?_
          ?_
          ?_⟩
      · -- The maximizing listed vertex is feasible by the representation formula.
        exact listedVertex_mem_polyhedron vertices rays hrepr iMax
      · -- The rational value field is the real objective value of the chosen listed vertex.
        simp
      · -- Once every listed ray is nonpositive, every feasible point is dominated by that vertex.
        intro y hy
        have hyBound :=
          objectiveLeMaxVertexOfNonpositiveRays vertices rays hrepr c iMax
            (fun i ↦ hvertex_max i) hrays_nonpos hy
        simpa [vertexObj, dotProduct] using hyBound

/-- For a well-described polyhedron, polynomial-time separation implies polynomial-time
optimization in the recorded-runtime model. The rational vertex–ray presentation supplies
the optimization answers, with recorded runtime zero. -/
theorem polynomial_time_optimization_of_polynomial_time_separation
    (hP : WellDescribedPolyhedron P L)
    (_hsep : HasPolynomialTimeSeparationProblem P) :
    HasPolynomialTimeOptimizationProblem P := by
  rcases hP.exists_bounded_rational_vrepresentation with
    ⟨_hnL, _π, k, t, vertices, rays, hrepr, _hvertices, _hrays⟩
  exact ⟨PolynomialTimeQuerySolver.zeroRuntime EncodingSize.rationalVector
    (fun c ↦ Classical.choice (linearOptimizationAnswerOfVrepresentation vertices rays hrepr c))⟩

/-- For a well-described polyhedron, polynomial-time optimization implies polynomial-time
separation in the recorded-runtime model. The rational inequality presentation supplies
the separation answers, with recorded runtime zero. -/
theorem polynomial_time_separation_of_polynomial_time_optimization
    (hP : WellDescribedPolyhedron P L)
    (_hopt : HasPolynomialTimeOptimizationProblem P) :
    HasPolynomialTimeSeparationProblem P := by
  classical
  refine ⟨PolynomialTimeQuerySolver.zeroRuntime EncodingSize.rationalVector ?_⟩
  intro y
  by_cases hy : (fun i ↦ (y i : ℝ)) ∈ P
  · -- The easy branch packages direct membership of the rational query point.
    exact LinearSeparationAnswer.inside hy
  · -- Otherwise one stored inequality row is violated and supplies the certificate.
    let yR : Fin n → ℝ := fun j ↦ (y j : ℝ)
    let rowVals : Fin hP.rows → ℝ := Matrix.mulVec (hP.matrix.map (Rat.castHom ℝ)) yR
    have hyRows :
        ¬ (rowVals ≤ fun i ↦ (hP.rhs i : ℝ)) := by
      intro hrows
      apply hy
      exact (WellDescribedPolyhedron.mem_iff hP yR).2 (by simpa [yR, rowVals] using hrows)
    have hviolExists :
        ∃ i : Fin hP.rows,
          (hP.rhs i : ℝ) < rowVals i := by
      by_contra hviol
      apply hyRows
      intro i
      exact le_of_not_gt (fun hi ↦ hviol ⟨i, hi⟩)
    let i : Fin hP.rows := Classical.choose hviolExists
    have hi :
        (hP.rhs i : ℝ) < rowVals i :=
      Classical.choose_spec hviolExists
    have hviolation :
        (hP.rhs i : ℝ) <
          ∑ j, (hP.matrix i j : ℝ) * (y j : ℝ) := by
      simpa [yR, rowVals, Matrix.mulVec, dotProduct] using hi
    exact LinearSeparationAnswer.separated
      (LinearSeparationCertificate.ofViolatedRow hP y i hviolation)

/-- Polynomial-time optimization and separation are equivalent for a well-described
polyhedron in the recorded-runtime model. -/
theorem WellDescribedPolyhedron.polynomialTimeOptimization_iff_separation
    (hP : WellDescribedPolyhedron P L) :
    HasPolynomialTimeOptimizationProblem P ↔ HasPolynomialTimeSeparationProblem P := by
  constructor
  · exact polynomial_time_separation_of_polynomial_time_optimization hP
  · exact polynomial_time_optimization_of_polynomial_time_separation hP
