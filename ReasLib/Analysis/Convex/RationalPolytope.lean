module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Analysis.Convex.Polytope
public import ReasLib.Optimization.LinearProgramming
import ReasLib.Analysis.Convex.MatrixPolyhedron.EncodingBounds
import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Rational polytopes

A rational polytope is the real convex hull of finitely many rational
vectors. Rationality is preserved by rational linear images, Minkowski
addition, and taking the convex hull of a finite union.

Rational polytopes admit descriptions by rational linear inequalities,
and nonempty bounded rational matrix polyhedra admit rational vertex
presentations. A fixed rational vertex family gives barycentric
coordinates and rational coordinatewise bounds for nonnegative
polytopes.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.12 and 7.5.
-/

open scoped BigOperators Matrix Pointwise

public section

/-- A rational polytope is the real convex hull of a finite family of rational vectors. -/
@[expose] def Set.IsRationalPolytope {n : ℕ} (P : Set (Fin n → ℝ)) : Prop :=
  ∃ k : ℕ,
    ∃ v : Fin k → Fin n → ℚ,
      P = convexHull ℝ (Set.range fun i : Fin k ↦ fun j : Fin n ↦ (v i j : ℝ))

/-- The convex hull of a finite union of rational polytopes is a rational polytope. -/
theorem Set.IsRationalPolytope.convexHull_iUnion
    {d k : ℕ}
    (Q : Fin k → Set (Fin d → ℝ))
    (hQ : ∀ i, (Q i).IsRationalPolytope) :
    (convexHull ℝ (⋃ i : Fin k, Q i)).IsRationalPolytope := by
  classical
  choose m vertex hvertex using hQ
  let e :
      Fin (Fintype.card (Sigma fun i : Fin k ↦ Fin (m i))) ≃
        Sigma fun i : Fin k ↦ Fin (m i) :=
    (Fintype.equivFin (Sigma fun i : Fin k ↦ Fin (m i))).symm
  have hvertex_subset :
      Set.range (fun a : Sigma fun i : Fin k ↦ Fin (m i) ↦
          fun j : Fin d ↦ (vertex a.1 a.2 j : ℝ)) ⊆
        ⋃ i : Fin k, Q i := by
    rintro x ⟨a, rfl⟩
    have hx :
        (fun j : Fin d ↦ (vertex a.1 a.2 j : ℝ)) ∈
          convexHull ℝ (Set.range fun t : Fin (m a.1) ↦ fun j : Fin d ↦ (vertex a.1 t j : ℝ)) :=
      subset_convexHull ℝ _ ⟨a.2, rfl⟩
    rw [← hvertex a.1] at hx
    exact Set.mem_iUnion.2 ⟨a.1, hx⟩
  have hiUnion_subset :
      (⋃ i : Fin k, Q i) ⊆
        convexHull ℝ
          (Set.range fun a : Sigma fun i : Fin k ↦ Fin (m i) ↦
            fun j : Fin d ↦ (vertex a.1 a.2 j : ℝ)) := by
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
    rw [hvertex i] at hxi
    refine (convexHull_mono ?_) hxi
    rintro y ⟨j, rfl⟩
    exact ⟨⟨i, j⟩, rfl⟩
  have hEqSigma :
      convexHull ℝ (⋃ i : Fin k, Q i) =
        convexHull ℝ
          (Set.range fun a : Sigma fun i : Fin k ↦ Fin (m i) ↦
            fun j : Fin d ↦ (vertex a.1 a.2 j : ℝ)) := by
    apply Set.Subset.antisymm
    · exact convexHull_min hiUnion_subset (convex_convexHull ℝ _)
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      exact subset_convexHull ℝ _ (hvertex_subset hx)
  have hRange :
      Set.range (fun a : Sigma fun i : Fin k ↦ Fin (m i) ↦
          fun j : Fin d ↦ (vertex a.1 a.2 j : ℝ)) =
        Set.range (fun i : Fin (Fintype.card (Sigma fun i : Fin k ↦ Fin (m i))) ↦
          fun j : Fin d ↦ (vertex (e i).1 (e i).2 j : ℝ)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨e.symm a, ?_⟩
      ext j
      simpa using congrArg (fun b : Sigma fun i : Fin k ↦ Fin (m i) ↦ vertex b.1 b.2 j)
        (e.apply_symm_apply a)
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
  refine ⟨Fintype.card (Sigma fun i : Fin k ↦ Fin (m i)),
    fun i j ↦ vertex (e i).1 (e i).2 j, ?_⟩
  rw [hEqSigma, hRange]

/-- A finite rational vertex presentation makes a set a real polytope. -/
theorem Set.IsRationalPolytope.isPolytope
    {n : ℕ} {P : Set (Fin n → ℝ)} (hP : P.IsRationalPolytope) :
    P.IsPolytope ℝ := by
  rcases hP with ⟨k, v, rfl⟩
  exact ⟨Set.range (fun i : Fin k ↦ fun j : Fin n ↦ (v i j : ℝ)), Set.finite_range _, rfl⟩

/-- Applying a rational linear map to a rational polytope preserves a
rational vertex presentation. -/
lemma Set.IsRationalPolytope.image_rat_mulVec
    {m n : ℕ}
    {P : Set (Fin m → ℝ)}
    (hP : P.IsRationalPolytope)
    (A : Matrix (Fin n) (Fin m) ℚ) :
    ((fun x : Fin m → ℝ ↦ (A.map (Rat.castHom ℝ)) *ᵥ x) '' P).IsRationalPolytope := by
  rcases hP with ⟨k, v, hv⟩
  let w : Fin k → Fin n → ℚ := fun i ↦ A *ᵥ v i
  have hlin : IsLinearMap ℝ (fun x : Fin m → ℝ ↦ (A.map (Rat.castHom ℝ)) *ᵥ x) := by
    refine ⟨?_, ?_⟩
    · intro x y
      ext i
      simp [Matrix.mulVec_add]
    · intro a x
      ext i
      simp [Matrix.mulVec_smul]
  refine ⟨k, w, ?_⟩
  rw [hv, hlin.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    simp [w, Matrix.mulVec, dotProduct]
  · rintro ⟨i, rfl⟩
    refine ⟨fun j : Fin m ↦ (v i j : ℝ), ⟨i, rfl⟩, ?_⟩
    ext j
    simp [w, Matrix.mulVec, dotProduct]

/-- Minkowski sums of rational polytopes stay rational. -/
lemma Set.IsRationalPolytope.add
    {n : ℕ}
    {P Q : Set (Fin n → ℝ)}
    (hP : P.IsRationalPolytope)
    (hQ : Q.IsRationalPolytope) :
    (P + Q).IsRationalPolytope := by
  rcases hP with ⟨k, v, hv⟩
  rcases hQ with ⟨l, w, hw⟩
  let e : Fin (Fintype.card (Fin k × Fin l)) ≃ Fin k × Fin l :=
    (Fintype.equivFin (Fin k × Fin l)).symm
  refine ⟨Fintype.card (Fin k × Fin l), fun a i ↦ v (e a).1 i + w (e a).2 i, ?_⟩
  rw [hv, hw, ← convexHull_add]
  congr 1
  ext x
  constructor
  · rintro ⟨u, ⟨i, rfl⟩, z, ⟨j, rfl⟩, rfl⟩
    refine ⟨e.symm (i, j), ?_⟩
    ext s
    simp [e]
  · rintro ⟨a, rfl⟩
    exact
      Set.mem_add.2
        ⟨fun i : Fin n ↦ (v (e a).1 i : ℝ), ⟨(e a).1, rfl⟩,
          fun i : Fin n ↦ (w (e a).2 i : ℝ), ⟨(e a).2, rfl⟩, by
            ext s
            simp [e]⟩

/-- Every rational polytope in `ℝ^n` admits a rational matrix
presentation. -/
lemma rationalPolytope_eq_rationalMatrixPolyhedron
    {n : ℕ} {P : Set (Fin n → ℝ)} (hP : P.IsRationalPolytope) :
    ∃ m : ℕ,
      ∃ A : Matrix (Fin m) (Fin n) ℚ,
        ∃ b : Fin m → ℚ,
          P = rational_matrix_polyhedron A b := by
  rcases hP with ⟨k, v, rfl⟩
  let verticesReal : Fin k → Fin n → ℝ := fun i j ↦ (v i j : ℝ)
  let rays0 : Fin 0 → Fin n → ℚ := Fin.elim0
  let L : ℕ := ∑ j : Fin k, EncodingSize.rationalVector (v j)
  have hVertices :
      ∀ j : Fin k, EncodingSize.rationalVector (v j) ≤ L := by
    intro j
    -- Bound each listed vertex encoding by the total encoding budget.
    dsimp [L]
    exact Finset.single_le_sum
      (fun j' _ ↦ Nat.zero_le (EncodingSize.rationalVector (v j')))
      (Finset.mem_univ j)
  rcases EncodingSize.exists_bounded_hrep
      v
      rays0
      L
      hVertices
      (by intro j; exact Fin.elim0 j) with
    ⟨π, m, A, b, hrepr, -, -⟩
  refine ⟨m, A, b, ?_⟩
  have hConeEmpty :
      Conic.cone ℝ (Set.range fun i : Fin 0 ↦ fun j : Fin n ↦ (rays0 i j : ℝ)) =
        ({0} : Set (Fin n → ℝ)) := by
    -- The empty ray family generates only the zero vector.
    simpa using (Conic.cone_empty (R := ℝ) : Conic.cone ℝ (∅ : Set (Fin n → ℝ)) = ({0} : Set (Fin n → ℝ)))
  have hAddZero :
      convexHull ℝ (Set.range verticesReal) + ({0} : Set (Fin n → ℝ)) =
        convexHull ℝ (Set.range verticesReal) := by
    -- Adding the zero singleton does not change the convex hull.
    ext x
    constructor
    · intro hx
      rcases Set.mem_add.mp hx with ⟨y, hy, z, hz, hsum⟩
      have hzZero : z = 0 := Set.mem_singleton_iff.mp hz
      have hyEq : y = x := by
        simpa [hzZero] using hsum
      simpa [hyEq] using hy
    · intro hx
      exact Set.mem_add.mpr ⟨x, hx, 0, Set.mem_singleton 0, by simp⟩
  calc
    convexHull ℝ (Set.range verticesReal)
        = convexHull ℝ (Set.range verticesReal) +
            ({0} : Set (Fin n → ℝ)) := by
              symm
              exact hAddZero
    _ = convexHull ℝ (Set.range verticesReal) +
          Conic.cone ℝ (Set.range fun i : Fin 0 ↦ fun j : Fin n ↦ (rays0 i j : ℝ)) := by
            rw [hConeEmpty]
    _ = rational_matrix_polyhedron A b := hrepr

/-- A finite family of rational polytopes admits simultaneous rational
matrix descriptions. -/
lemma exists_rationalMatrixPolyhedronDescriptions
    {n k : ℕ}
    {P : Fin k → Set (Fin n → ℝ)}
    (hP : ∀ i : Fin k, (P i).IsRationalPolytope) :
    ∃ m : Fin k → ℕ,
      ∃ A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ,
        ∃ b : ∀ i : Fin (k), Fin (m i) → ℚ,
          ∀ i : Fin k, P i = rational_matrix_polyhedron (A i) (b i) := by
  classical
  -- Choose one rational H-description for each rational polytope piece independently.
  choose m A b hAb using fun i : Fin k ↦ rationalPolytope_eq_rationalMatrixPolyhedron (hP i)
  exact ⟨m, A, b, hAb⟩

/-- If a rational inequality system defines a nonempty rational polytope, then the corresponding
homogeneous system has only the zero solution. -/
lemma homogeneousMatrixPolyhedron_eq_singleton_zero_of_rationalPolytope
    {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ}
    (hP : (rational_matrix_polyhedron A b).IsRationalPolytope)
    (hP_nonempty : (rational_matrix_polyhedron A b).Nonempty) :
    rational_matrix_polyhedron A 0 = ({0} : Set (Fin n → ℝ)) := by
  let P : Set (Fin n → ℝ) := rational_matrix_polyhedron A b
  have hP_bounded : Bornology.IsBounded P := hP.isPolytope.isBounded
  have hrec_zero : recessionCone ℝ P = ({0} : Set (Fin n → ℝ)) :=
    hP_bounded.recessionCone_eq_singleton_zero hP_nonempty
  have hrec : recessionCone ℝ P = rational_matrix_polyhedron A 0 := by
    rw [show P = primal_feasible_region (A.map (Rat.castHom ℝ))
      (fun i ↦ (b i : ℝ)) from rfl]
    rw [polyhedron_recessionCone_eq_homogeneous_solution_set
      (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) hP_nonempty]
    ext x
    simp only [Set.mem_setOf_eq, mem_rational_matrix_polyhedron, Pi.zero_apply, Rat.cast_zero]
    rfl
  exact hrec.symm.trans hrec_zero

/-- Removing empty pieces from a finite rational-polytope family does
not change its union, and the remaining family is pointwise nonempty. -/
lemma exists_reindexedNonemptyRationalPolytopeFamily
    {n k : ℕ}
    (P : Fin k → Set (Fin n → ℝ))
    (hP : ∀ i : Fin k, (P i).IsRationalPolytope) :
    ∃ k' : ℕ,
      ∃ P' : Fin k' → Set (Fin n → ℝ),
        (∀ i : Fin k', (P' i).IsRationalPolytope) ∧
        (∀ i : Fin k', (P' i).Nonempty) ∧
        (⋃ i : Fin k, P i) = ⋃ i : Fin k', P' i := by
  classical
  let I := {i : Fin k // (P i).Nonempty}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let P' : Fin (Fintype.card I) → Set (Fin n → ℝ) := fun j ↦ P ((e.symm j).1)
  refine ⟨Fintype.card I, P', ?_, ?_, ?_⟩
  · intro j
    -- Each reindexed piece comes from one of the original rational polytope pieces.
    exact hP ((e.symm j).1)
  · intro j
    -- The subtype index records nonemptiness for the retained piece.
    exact (e.symm j).2
  · -- Compare both unions by transporting witnesses through the finite reindexing equivalence.
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
      let ii : I := ⟨i, ⟨x, hxi⟩⟩
      refine Set.mem_iUnion.2 ⟨e ii, ?_⟩
      simpa [P', ii]
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨j, hxj⟩
      refine Set.mem_iUnion.2 ⟨(e.symm j).1, ?_⟩
      simpa [P'] using hxj

/-- A nonempty bounded rational matrix polyhedron is a rational
polytope. -/
lemma rationalMatrixPolyhedron_isRationalPolytope_of_nonempty_bounded
    {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ}
    (hP_nonempty : (rational_matrix_polyhedron A b).Nonempty)
    (hP_bounded : Bornology.IsBounded (rational_matrix_polyhedron A b)) :
    (rational_matrix_polyhedron A b).IsRationalPolytope := by
  classical
  let P : Set (Fin n → ℝ) := rational_matrix_polyhedron A b
  have hP_polyhedron : is_polyhedron P := by
    -- Re-express the rational system as an ordinary real polyhedron.
    refine (is_polyhedron_iff).2 ?_
    exact ⟨m, A.map (Rat.castHom ℝ), fun i ↦ (b i : ℝ), rfl⟩
  rcases (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).1 hP_polyhedron with
    ⟨Q, hQ_polytope, q, rays, hP_repr⟩
  rcases hQ_polytope with ⟨V, hV_finite, hQ_eq⟩
  have hQ_polytope' : Q.IsPolytope ℝ := ⟨V, hV_finite, hQ_eq⟩
  obtain ⟨p, vertex, -, hV_range⟩ := hV_finite.fin_param
  have hP_rec_zero : recessionCone ℝ P = ({0} : Set (Fin n → ℝ)) :=
    hP_bounded.recessionCone_eq_singleton_zero hP_nonempty
  have hP_rec_rays :
      recessionCone ℝ P = Conic.finitelyGeneratedCone (R := ℝ) rays := by
    -- Compute the recession cone from the polytope and ray decomposition.
    have hP_repr' :
        P = convexHull ℝ (Set.range vertex) + Conic.finitelyGeneratedCone (R := ℝ) rays := by
      calc
        P = Q + Conic.finitelyGeneratedCone (R := ℝ) rays := hP_repr
        _ = convexHull ℝ V + Conic.finitelyGeneratedCone (R := ℝ) rays := by rw [hQ_eq]
        _ = convexHull ℝ (Set.range vertex) + Conic.finitelyGeneratedCone (R := ℝ) rays := by rw [hV_range]
    exact
      polyhedron_recessionCone_eq_finitely_generated_cone
        (A.map (Rat.castHom ℝ))
        (fun i ↦ (b i : ℝ))
        vertex
        rays
        hP_nonempty
        hP_repr'
  have hcone_zero : Conic.finitelyGeneratedCone (R := ℝ) rays = ({0} : Set (Fin n → ℝ)) := by
    calc
      Conic.finitelyGeneratedCone (R := ℝ) rays = recessionCone ℝ P := hP_rec_rays.symm
      _ = ({0} : Set (Fin n → ℝ)) := hP_rec_zero
  have hP_eq_Q : P = Q := by
    -- Once the recession cone vanishes, the polyhedron is exactly its bounded polytope part.
    calc
      P = Q + Conic.finitelyGeneratedCone (R := ℝ) rays := hP_repr
      _ = Q + ({0} : Set (Fin n → ℝ)) := by rw [hcone_zero]
      _ = Q := by
            ext x
            constructor
            · intro hx
              rcases Set.mem_add.mp hx with ⟨y, hy, z, hz, hsum⟩
              have hz0 : z = 0 := Set.mem_singleton_iff.mp hz
              have hyx : y = x := by simpa [hz0] using hsum
              simpa [hyx] using hy
            · intro hx
              exact Set.mem_add.mpr ⟨x, hx, 0, Set.mem_singleton 0, by simp⟩
  have hP_polytope : P.IsPolytope ℝ := by
    simpa [hP_eq_Q] using hQ_polytope'
  rcases hP_polytope with ⟨Vpoly, hVpoly_finite, hP_hull⟩
  have hP_compact : IsCompact P := by
    -- A polytope is compact because it is the convex hull of finitely many points.
    rw [hP_hull]
    exact hVpoly_finite.isCompact_convexHull ℝ
  have hP_convex : Convex ℝ P := by
    rw [hP_hull]
    exact convex_convexHull ℝ Vpoly
  have hPext_subset :
      P.extremePoints ℝ ⊆ Vpoly := by
    intro x hx
    rw [hP_hull] at hx
    exact extremePoints_convexHull_subset hx
  have hPext_finite : (P.extremePoints ℝ).Finite :=
    hVpoly_finite.subset hPext_subset
  have hP_eq_convexHull_extreme :
      P = convexHull ℝ (P.extremePoints ℝ) := by
    have hclosure := closure_convexHull_extremePoints hP_compact hP_convex
    calc
      P = closure (convexHull ℝ (P.extremePoints ℝ)) := by
            simpa using hclosure.symm
      _ = convexHull ℝ (P.extremePoints ℝ) := by
            exact (hPext_finite.isClosed_convexHull ℝ).closure_eq
  obtain ⟨t, xext, -, hxext_range⟩ := hPext_finite.fin_param
  let L : ℕ :=
    (∑ i : Fin m, ∑ j : Fin n, EncodingSize.rational (A i j)) +
      ∑ i : Fin m, EncodingSize.rational (b i)
  have hA_bound : ∀ i j, EncodingSize.rational (A i j) ≤ L := by
    intro i j
    have hij :
        EncodingSize.rational (A i j) ≤
          ∑ j' : Fin n, EncodingSize.rational (A i j') := by
      exact Finset.single_le_sum
        (fun j' _ ↦ Nat.zero_le (EncodingSize.rational (A i j')))
        (Finset.mem_univ j)
    have hii :
        ∑ j' : Fin n, EncodingSize.rational (A i j') ≤
          ∑ i' : Fin m, ∑ j' : Fin n, EncodingSize.rational (A i' j') := by
      exact Finset.single_le_sum
        (fun i' _ ↦ Nat.zero_le (∑ j' : Fin n, EncodingSize.rational (A i' j')))
        (Finset.mem_univ i)
    calc
      EncodingSize.rational (A i j) ≤
          ∑ j' : Fin n, EncodingSize.rational (A i j') := hij
      _ ≤ ∑ i' : Fin m, ∑ j' : Fin n, EncodingSize.rational (A i' j') := hii
      _ ≤ L := Nat.le.intro rfl
  have hb_bound : ∀ i : Fin m, EncodingSize.rational (b i) ≤ L := by
    intro i
    have hi :
        EncodingSize.rational (b i) ≤
          ∑ i' : Fin m, EncodingSize.rational (b i') := by
      exact Finset.single_le_sum
        (fun i' _ ↦ Nat.zero_le (EncodingSize.rational (b i')))
        (Finset.mem_univ i)
    calc
      EncodingSize.rational (b i) ≤ ∑ i' : Fin m, EncodingSize.rational (b i') := hi
      _ ≤ L := Nat.le_add_left _ _
  obtain ⟨π, hπ⟩ := rational_vertices_have_polynomially_bounded_encoding_size
  choose vertexQ hvertexQ_eq hvertexQ_bound using
    fun i : Fin t ↦ by
      have hxext_mem : xext i ∈ P.extremePoints ℝ := by
        rw [← hxext_range]
        exact Set.mem_range_self i
      exact hπ A b L hA_bound hb_bound (xext i) hxext_mem
  refine ⟨t, vertexQ, ?_⟩
  have hvertexQ_range :
      Set.range (fun i : Fin t ↦ fun j : Fin n ↦ (vertexQ i j : ℝ)) = P.extremePoints ℝ := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rw [← hxext_range]
      exact ⟨i, hvertexQ_eq i⟩
    · intro hx
      rw [← hxext_range] at hx
      rcases hx with ⟨i, rfl⟩
      exact ⟨i, (hvertexQ_eq i).symm⟩
  -- Replace the compact convex polyhedron by the convex hull of its rational extreme points.
  calc
    P = convexHull ℝ (P.extremePoints ℝ) := hP_eq_convexHull_extreme
    _ = convexHull ℝ (Set.range fun i : Fin t ↦ fun j : Fin n ↦ (vertexQ i j : ℝ)) := by
          rw [← hvertexQ_range]

/-- Extend a finite-support affine combination to all of `Fin p` by
setting the outside coefficients to zero. -/
private lemma affineCombination_extendByZero
    {n p : ℕ}
    {vertex : Fin p → Fin n → ℚ}
    {s : Finset (Fin p)}
    {w : Fin p → ℝ}
    {x : Fin n → ℝ}
    (hx : s.affineCombination ℝ (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ)) w = x)
    (hw_nonneg : ∀ j ∈ s, 0 ≤ w j)
    (hw_sum : s.sum w = 1) :
    ∃ coeff : Fin p → ℝ,
      (∀ j, 0 ≤ coeff j) ∧
        (∑ j, coeff j = 1) ∧
        (∑ j, coeff j • (fun i : Fin n ↦ (vertex j i : ℝ)) = x) := by
  classical
  let coeff : Fin p → ℝ := Set.indicator (↑s) w
  refine ⟨coeff, ?_, ?_, ?_⟩
  · -- The indicator extension keeps the original weights on `s` and vanishes elsewhere.
    intro j
    by_cases hj : j ∈ s
    · simp [coeff, hj, hw_nonneg j hj]
    · simp [coeff, hj]
  · -- The full-index sum of the indicator extension matches the original affine normalization.
    have hsum_indicator :
        ∑ j, coeff j = s.sum w := by
      simpa [coeff] using
        (Finset.sum_indicator_subset w (Finset.subset_univ s))
    exact hsum_indicator.trans hw_sum
  · have hs :
        s.affineCombination ℝ (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ)) w =
          Finset.univ.affineCombination ℝ
            (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ)) coeff := by
      simpa [coeff] using
        (Finset.affineCombination_indicator_subset
          (k := ℝ)
          (w := w)
          (p := fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ))
          (h := Finset.subset_univ s))
    have hcoeff_sum : ∑ j, coeff j = 1 := by
      have hsum_indicator :
          ∑ j, coeff j = s.sum w := by
        simpa [coeff] using
          (Finset.sum_indicator_subset w (Finset.subset_univ s))
      exact hsum_indicator.trans hw_sum
    have hlinear :
        Finset.univ.affineCombination ℝ
            (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ)) coeff =
          ∑ j, coeff j • (fun i : Fin n ↦ (vertex j i : ℝ)) := by
      rw [Finset.affineCombination_eq_linear_combination
        Finset.univ
        (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ))
        coeff
        hcoeff_sum]
    -- Rewrite the affine-combination witness into the linear-combination form used here.
    calc
      ∑ j, coeff j • (fun i : Fin n ↦ (vertex j i : ℝ)) =
          Finset.univ.affineCombination ℝ
            (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ)) coeff := hlinear.symm
      _ = s.affineCombination ℝ (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ)) w := hs.symm
      _ = x := hx

/-- A nonnegative rational polytope admits a fixed finite barycentric
parametrization, and the same rational vertex family yields coordinatewise big-`M` bounds. -/
lemma Set.IsRationalPolytope.exists_barycentric_data_with_bounds
    {n : ℕ}
    (P : Set (Fin n → ℝ))
    (hP_rational : P.IsRationalPolytope)
    (hP_nonneg : P ⊆ Set.Ici (0 : Fin n → ℝ))
    :
    ∃ p : ℕ, ∃ vertex : Fin p → Fin n → ℚ, ∃ M : Fin n → ℚ,
      (∀ i j, 0 ≤ vertex j i ∧ vertex j i ≤ M i) ∧
      P = convexHull ℝ (Set.range fun j : Fin p ↦ fun i : Fin n ↦ (vertex j i : ℝ)) ∧
      (∀ x, x ∈ P ↔
        ∃ coeff : Fin p → ℝ,
          (∀ j, 0 ≤ coeff j) ∧
            (∑ j, coeff j = 1) ∧
            (∑ j, coeff j • (fun i : Fin n ↦ (vertex j i : ℝ)) = x)) := by
  rcases hP_rational with ⟨p, vertex, hP_eq⟩
  let pts : Fin p → Fin n → ℝ := fun j i ↦ (vertex j i : ℝ)
  let M : Fin n → ℚ := fun i ↦ ∑ j, vertex j i
  refine ⟨p, vertex, M, ?_, hP_eq, ?_⟩
  · -- Each listed vertex already lies in `P`, so nonnegativity of `P` gives coordinate bounds.
    intro i j
    have hvertex_mem : pts j ∈ P := by
      rw [hP_eq]
      exact subset_convexHull ℝ (Set.range pts) (Set.mem_range_self j)
    have hvertex_nonneg_real : 0 ≤ pts j i := by
      exact (hP_nonneg hvertex_mem) i
    have hvertex_nonneg : 0 ≤ vertex j i := by
      have hcast_nonneg : (0 : ℝ) ≤ (vertex j i : ℝ) := by
        simpa [pts] using hvertex_nonneg_real
      exact_mod_cast hcast_nonneg
    have hsum_nonneg : ∀ l : Fin p, 0 ≤ vertex l i := by
      intro l
      have hl_mem : pts l ∈ P := by
        rw [hP_eq]
        exact subset_convexHull ℝ (Set.range pts) (Set.mem_range_self l)
      have hl_nonneg_real : 0 ≤ pts l i := by
        exact (hP_nonneg hl_mem) i
      have hcast_nonneg : (0 : ℝ) ≤ (vertex l i : ℝ) := by
        simpa [pts] using hl_nonneg_real
      exact_mod_cast hcast_nonneg
    have hvertex_le_M : vertex j i ≤ M i := by
      dsimp [M]
      exact Finset.single_le_sum (fun l _hl ↦ hsum_nonneg l) (Finset.mem_univ j)
    exact ⟨hvertex_nonneg, hvertex_le_M⟩
  · intro x
    constructor
    · intro hxP
      rw [hP_eq, convexHull_range_eq_exists_affineCombination] at hxP
      rcases hxP with ⟨s, w, hw_nonneg, hw_sum, hx⟩
      exact affineCombination_extendByZero hx hw_nonneg hw_sum
    · rintro ⟨coeff, hcoeff_nonneg, hcoeff_sum, hcoeff_eq⟩
      rw [hP_eq, convexHull_range_eq_exists_affineCombination]
      refine ⟨Finset.univ, coeff, ?_, hcoeff_sum, ?_⟩
      · simpa using hcoeff_nonneg
      · -- Express the full-index linear combination as an affine combination.
        rw [Finset.affineCombination_eq_linear_combination
          Finset.univ
          (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ))
          coeff
          hcoeff_sum]
        exact hcoeff_eq

/-- A finite union of rational polytopes is closed. -/
lemma isClosed_iUnion_rationalPolytopes
    {n k : ℕ}
    (P : Fin k → Set (Fin n → ℝ))
    (hP : ∀ i, (P i).IsRationalPolytope) :
    IsClosed (⋃ i, P i) := by
  classical
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  rcases hP i with ⟨m, vertex, hPi⟩
  rw [hPi]
  simpa using
    (Set.finite_range
      (fun j : Fin m ↦ fun t : Fin n ↦ (vertex j t : ℝ))).isClosed_convexHull (𝕜 := ℝ)

/-- The convex hull of a finitely indexed rational vertex family is a
rational polytope. -/
lemma isRationalPolytope_convexHull_range_of_fintype
    {n : ℕ}
    {ι : Type*}
    [Fintype ι]
    (vertex : ι → Fin n → ℚ) :
    (convexHull ℝ (Set.range fun j : ι ↦ fun i : Fin n ↦ (vertex j i : ℝ))).IsRationalPolytope := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j i ↦ vertex (e j) i, ?_⟩
  ext x
  constructor
  · intro hx
    have hrange :
        Set.range (fun j : Fin (Fintype.card ι) ↦ fun i : Fin n ↦ ((vertex (e j) i : ℚ) : ℝ)) =
          Set.range (fun j : ι ↦ fun i : Fin n ↦ (vertex j i : ℝ)) := by
      ext y
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, by simp [e]⟩
    simpa [hrange] using hx
  · intro hx
    have hrange :
        Set.range (fun j : Fin (Fintype.card ι) ↦ fun i : Fin n ↦ ((vertex (e j) i : ℚ) : ℝ)) =
          Set.range (fun j : ι ↦ fun i : Fin n ↦ (vertex j i : ℝ)) := by
      ext y
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, by simp [e]⟩
    simpa [hrange] using hx
