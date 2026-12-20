/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.Homogenization
public import ReasLib.Analysis.Convex.MinkowskiWeyl
public import ReasLib.Analysis.Convex.Polytope
import ReasLib.Analysis.Convex.Cone.Bounded
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import ReasLib.Analysis.Normed.BoundedSet

/-!
# The Minkowski–Weyl theorem for matrix polyhedra

A polyhedron is a Minkowski sum of a polytope and a finitely generated cone.
The bounded polyhedra are precisely the polytopes. Rational polyhedra admit
presentations with rational points and rays. For a nonempty polyhedron, any
prescribed finite family generating its recession cone can serve as the cone
generators in the sum.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 3.5.2, 4.8, and 4.9.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

/-- Minkowski–Weyl theorem. A subset `P` of `ℝ^n` is a polyhedron if
and only if `P` is the Minkowski sum of a polytope and a finitely generated cone. -/
theorem is_polyhedron_iff_eq_polytope_add_finitely_generated_cone
    {n : ℕ} {P : Set (Fin n → ℝ)} :
    is_polyhedron P ↔
      ∃ Q : Set (Fin n → ℝ),
        Q.IsPolytope ℝ ∧
        ∃ q : ℕ, ∃ rays : Fin q → Fin n → ℝ,
          P = Q + Conic.finitelyGeneratedCone (R := ℝ) rays := by
  constructor
  · rintro ⟨m, A, b, rfl⟩
    let C : Set (Fin (n + 1) → ℝ) := primal_feasible_region (homogenized_polyhedron_matrix A b) 0
    have hC_polyhedral : is_polyhedral_cone C := by
      -- The homogenized system is already homogeneous, so it is a polyhedral cone by definition.
      refine (is_polyhedral_cone_iff).2 ?_
      exact ⟨m + 1, homogenized_polyhedron_matrix A b, rfl⟩
    rcases (finitely_generated_cone_iff_polyhedral_cone.mpr hC_polyhedral) with ⟨k, R, hR⟩
    have hlast_nonneg : ∀ j : Fin k, 0 ≤ R (Fin.last n) j := by
      intro j
      have hj_cone :
          (fun i : Fin (n + 1) ↦ R i j) ∈ ((matrix_cone R :
            PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) :=
        matrix_column_mem_matrix_cone R j
      have hj_hom : (fun i : Fin (n + 1) ↦ R i j) ∈ C := by
        rw [hR]
        exact hj_cone
      have hj_hom' :
          Fin.snoc (fun i : Fin n ↦ R i.castSucc j) (R (Fin.last n) j) ∈ C := by
        convert hj_hom using 1
        ext i
        cases i using Fin.lastCases with
        | last =>
            simp [Fin.snoc_last]
        | cast i =>
            simp [Fin.snoc_castSucc]
      exact
        (mem_homogenized_polyhedron_cone_iff_general A b
          (fun i : Fin n ↦ R i.castSucc j) (R (Fin.last n) j)).1 hj_hom' |>.2
    let J₁ : Type := {j : Fin k // 0 < R (Fin.last n) j}
    let J₀ : Type := {j : Fin k // R (Fin.last n) j = 0}
    let v : J₁ → Fin n → ℝ := fun a i ↦ R i.castSucc a.1 / R (Fin.last n) a.1
    let r : J₀ → Fin n → ℝ := fun b i ↦ R i.castSucc b.1
    let Q : Set (Fin n → ℝ) := convexHull ℝ (Set.range v)
    let q : ℕ := Fintype.card J₀
    let e : Fin q ≃ J₀ := (Fintype.equivFin J₀).symm
    let rays : Fin q → Fin n → ℝ := fun i ↦ r (e i)
    have hrange_rays : Set.range rays = Set.range r := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, by simp [rays]⟩
    refine ⟨Q, ?_, q, rays, ?_⟩
    · -- The positive-height normalized generators give a finite vertex set for the slice.
      exact ⟨Set.range v, Set.finite_range v, rfl⟩
    · ext x
      constructor
      · intro hx
        have hx_hom :
            Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈ C := by
          simpa [C] using (mem_homogenized_polyhedron_cone_iff A b x).2 hx
        have hx_matrix :
            Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈ ((matrix_cone R :
              PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
          simpa [hR] using hx_hom
        have hx_slice : x ∈ Q + Conic.cone ℝ (Set.range r) := by
          simpa [Q, J₁, J₀, v, r] using
            (mem_columnCone_slice_one_iff
              R hlast_nonneg (x := x)).1 hx_matrix
        simpa [Q, Conic.finitelyGeneratedCone, hrange_rays] using hx_slice
      · intro hx
        have hx_slice : x ∈ Q + Conic.cone ℝ (Set.range r) := by
          simpa [Q, Conic.finitelyGeneratedCone, hrange_rays] using hx
        have hx_matrix :
            Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈ ((matrix_cone R :
              PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
          simpa [Q, J₁, J₀, v, r] using
            (mem_columnCone_slice_one_iff
              R hlast_nonneg (x := x)).2 hx_slice
        have hx_hom :
            Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈ C := by
          simpa [hR] using hx_matrix
        simpa [C] using (mem_homogenized_polyhedron_cone_iff A b x).1 hx_hom
  · rintro ⟨Q, hQ_polytope, q, rays, hP⟩
    rcases hQ_polytope with ⟨V, hV_finite, hQ⟩
    let s : Finset (Fin n → ℝ) := hV_finite.toFinset
    let e : Fin s.card ≃ ↥(s : Set (Fin n → ℝ)) := (Finset.equivFin s).symm
    let v : Fin s.card → Fin n → ℝ := fun i ↦ (e i).1
    have hV_range : Set.range v = V := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        simpa [s] using (e i).2
      · intro hx
        have hx' : x ∈ (s : Set (Fin n → ℝ)) := by
          simpa [s] using hx
        refine ⟨e.symm ⟨x, hx'⟩, ?_⟩
        simp [v]
    have hP_lift :
        P = convexHull ℝ (Set.range v) + Conic.finitelyGeneratedCone (R := ℝ) rays := by
      calc
        P = Q + Conic.finitelyGeneratedCone (R := ℝ) rays := hP
        _ = convexHull ℝ V + Conic.finitelyGeneratedCone (R := ℝ) rays := by rw [hQ]
        _ = convexHull ℝ (Set.range v) + Conic.finitelyGeneratedCone (R := ℝ) rays := by rw [← hV_range]
    let L : Matrix (Fin (n + 1)) (Fin (s.card + q)) ℝ := lifted_vertex_ray_matrix v rays
    have hL_polyhedral :
        is_polyhedral_cone (matrix_cone L : Set (Fin (n + 1) → ℝ)) := by
      exact matrix_cone_is_polyhedral L
    rcases (is_polyhedral_cone_iff.mp hL_polyhedral) with ⟨m, M, hM⟩
    refine (is_polyhedron_iff).2 ?_
    refine ⟨m, fun i j ↦ M i j.castSucc, fun i ↦ -M i (Fin.last n), ?_⟩
    calc
      P = {x : Fin n → ℝ |
            Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈ (matrix_cone L : Set (Fin (n + 1) → ℝ))} := by
            ext x
            simpa [L, hP_lift] using
              (mem_convexHull_add_cone_iff_mem_liftedCone
                (v := v) (rays := rays) (x := x))
      _ = {x : Fin n → ℝ | Fin.snoc x (1 : ℝ) ∈ primal_feasible_region M 0} := by
            ext x
            rw [hM]
      _ = primal_feasible_region (fun i j ↦ M i j.castSucc) (fun i ↦ -M i (Fin.last n)) := by
            exact slice_one_homogeneous_polyhedron_eq_polyhedron M

/-- Minkowski–Weyl theorem for polytopes. A subset `Q` of `ℝ^n` is a polytope if and only if
it is a bounded polyhedron. -/
theorem polytope_iff_bounded_polyhedron {n : ℕ} (Q : Set (Fin n → ℝ)) :
    Q.IsPolytope ℝ ↔ is_polyhedron Q ∧ Bornology.IsBounded Q := by
  constructor
  · intro hQ
    constructor
    · -- Use the Minkowski-Weyl decomposition with the zero cone
      -- to obtain a polyhedral presentation.
      refine
        (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).2
          ⟨Q, hQ, 0, Fin.elim0, ?_⟩
      ext x
      constructor
      · intro hx
        have hzero_mem :
            (0 : Fin n → ℝ) ∈ Conic.finitelyGeneratedCone (R := ℝ) (Fin.elim0 : Fin 0 → Fin n → ℝ) := by
          simp [Conic.finitelyGeneratedCone, Set.range_eq_empty, Conic.cone_empty]
        exact ⟨x, hx, 0, hzero_mem, by simp⟩
      · intro hx
        rcases hx with ⟨y, hy, z, hz, hsum⟩
        have hz_zero : z = 0 := by
          have hz_mem_zero : z ∈ ({0} : Set (Fin n → ℝ)) := by
            simpa [Conic.finitelyGeneratedCone, Set.range_eq_empty, Conic.cone_empty] using hz
          exact Set.mem_singleton_iff.mp hz_mem_zero
        have hy_eq_x : y = x := by
          simpa [hz_zero] using hsum
        simpa [hy_eq_x] using hy
    · -- Finite convex hulls are bounded.
      exact hQ.isBounded
  · intro hQ
    rcases hQ with ⟨hpolyhedron, hbounded⟩
    rcases (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).1 hpolyhedron with
      ⟨_, hP_polytope, q, rays, hQeq⟩
    rcases hP_polytope with ⟨V, hV_finite, hVeq⟩
    by_cases hV : V = ∅
    · -- If the polytope part is empty, then the whole Minkowski sum is empty.
      refine ⟨∅, Set.finite_empty, ?_⟩
      rw [hQeq, hVeq, hV]
      simp [convexHull_empty]
    · -- Otherwise choose a vertex `q` to expose a translated copy of the cone inside the set.
      have hV_nonempty : V.Nonempty := Set.nonempty_iff_ne_empty.mpr hV
      rcases hV_nonempty with ⟨q, hqV⟩
      have hq_conv : q ∈ convexHull ℝ V := subset_convexHull ℝ _ hqV
      have hcone_subset :
          ({q} + Conic.finitelyGeneratedCone (R := ℝ) rays) ⊆
            convexHull ℝ V + Conic.finitelyGeneratedCone (R := ℝ) rays := by
        intro x hx
        rcases hx with ⟨q', hq', y, hy, hxy⟩
        have hq'_eq : q' = q := Set.mem_singleton_iff.mp hq'
        have hq'_conv : q' ∈ convexHull ℝ V := by
          simpa [hq'_eq] using hq_conv
        exact ⟨q', hq'_conv, y, hy, hxy⟩
      have hbounded_rhs :
          Bornology.IsBounded (convexHull ℝ V + Conic.finitelyGeneratedCone (R := ℝ) rays) := by
        simpa [hQeq, hVeq] using hbounded
      have hcone_bounded : Bornology.IsBounded (Conic.finitelyGeneratedCone (R := ℝ) rays) :=
        Bornology.IsBounded.of_singleton_add_subset hcone_subset hbounded_rhs
      have hcone_zero : Conic.finitelyGeneratedCone (R := ℝ) rays = {0} :=
        Conic.IsCone.eq_singleton_zero_of_isBounded hcone_bounded
      refine ⟨V, hV_finite, ?_⟩
      rw [hQeq, hVeq]
      ext x
      constructor
      · intro hx
        rcases hx with ⟨y, hy, z, hz, hxyz⟩
        have hz_zero : z = 0 := by
          have hz_mem_zero : z ∈ ({0} : Set (Fin n → ℝ)) := by
            simpa [hcone_zero] using
              (show z ∈ Conic.finitelyGeneratedCone (R := ℝ) rays from hz)
          exact Set.mem_singleton_iff.mp hz_mem_zero
        have hy_eq_x : y = x := by
          simpa [hz_zero] using hxyz
        simpa [hy_eq_x] using hy
      · intro hx
        have hzero_mem : (0 : Fin n → ℝ) ∈ Conic.finitelyGeneratedCone (R := ℝ) rays := by
          simp [hcone_zero]
        exact ⟨x, hx, 0, hzero_mem, by simp⟩

/-- Every rational polyhedron is the Minkowski sum of the convex hull of finitely many
rational points and the cone generated by finitely many rational rays, viewed over `ℝ`. -/
lemma is_rational_polyhedron.exists_vertex_ray_presentation
    {k : ℕ} {P : Set (Fin k → ℝ)}
    (hP : is_rational_polyhedron P) :
    ∃ t s : ℕ, ∃ vertices : Fin t → Fin k → ℚ, ∃ rays : Fin s → Fin k → ℚ,
      P =
        convexHull ℝ (Set.range (fun i : Fin t ↦ fun u : Fin k ↦ (vertices i u : ℝ))) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun j : Fin s ↦ fun u : Fin k ↦ (rays j u : ℝ)) := by
  classical
  rcases (is_rational_polyhedron_iff.mp hP) with ⟨m, A, b, rfl⟩
  let Hℚ : Matrix (Fin (m + 1)) (Fin (k + 1)) ℚ :=
    Matrix.ratHomogenizedPolyhedronMatrix A b
  have hHℚ_map :
      Hℚ.map (Rat.castHom ℝ) =
        homogenized_polyhedron_matrix (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
    exact Matrix.ratHomogenizedPolyhedronMatrix_map A b
  rcases exists_rational_matrix_cone_of_rational_matrix_polyhedral_cone Hℚ with
    ⟨g, R, hR⟩
  have hR_homogenized :
      primal_feasible_region
          (homogenized_polyhedron_matrix (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) 0 =
        (matrix_cone (R.map (Rat.castHom ℝ)) : Set (Fin (k + 1) → ℝ)) := by
    -- Replace the rational homogeneous system by its rational generating columns.
    calc
      primal_feasible_region
          (homogenized_polyhedron_matrix (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) 0 =
          primal_feasible_region (Hℚ.map (Rat.castHom ℝ)) 0 := by
            rw [hHℚ_map]
      _ = (matrix_cone (R.map (Rat.castHom ℝ)) : Set (Fin (k + 1) → ℝ)) := hR
  have hlast_nonneg :
      ∀ j : Fin g, 0 ≤ (R.map (Rat.castHom ℝ)) (Fin.last k) j := by
    intro j
    have hj_cone :
        (fun i : Fin (k + 1) ↦ (R.map (Rat.castHom ℝ)) i j) ∈
          ((matrix_cone (R.map (Rat.castHom ℝ)) :
            PointedCone ℝ (Fin (k + 1) → ℝ)) : Set _) :=
      matrix_column_mem_matrix_cone (R.map (Rat.castHom ℝ)) j
    have hj_homogenized :
        (fun i : Fin (k + 1) ↦ (R.map (Rat.castHom ℝ)) i j) ∈
          primal_feasible_region
            (homogenized_polyhedron_matrix (A.map (Rat.castHom ℝ))
              (fun i ↦ (b i : ℝ))) 0 := by
      rw [hR_homogenized]
      exact hj_cone
    have hj_snoc :
        Fin.snoc
            (fun i : Fin k ↦ (R.map (Rat.castHom ℝ)) i.castSucc j)
            ((R.map (Rat.castHom ℝ)) (Fin.last k) j) ∈
          primal_feasible_region
            (homogenized_polyhedron_matrix (A.map (Rat.castHom ℝ))
              (fun i ↦ (b i : ℝ))) 0 := by
      -- Repackage a generator column as its visible block followed by its height.
      convert hj_homogenized using 1
      ext i
      cases i using Fin.lastCases with
      | last =>
          simp
      | cast i =>
          simp
    exact
      (mem_homogenized_polyhedron_cone_iff_general
        (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))
        (fun i : Fin k ↦ (R.map (Rat.castHom ℝ)) i.castSucc j)
        ((R.map (Rat.castHom ℝ)) (Fin.last k) j)).1 hj_snoc |>.2
  let J₁ : Type :=
    {j : Fin g // 0 < (R.map (Rat.castHom ℝ)) (Fin.last k) j}
  let J₀ : Type :=
    {j : Fin g // (R.map (Rat.castHom ℝ)) (Fin.last k) j = 0}
  let vertexℚ : J₁ → Fin k → ℚ :=
    fun a i ↦ R i.castSucc a.1 / R (Fin.last k) a.1
  let rayℚ : J₀ → Fin k → ℚ :=
    fun a i ↦ R i.castSucc a.1
  let t : ℕ := Fintype.card J₁
  let s : ℕ := Fintype.card J₀
  let vertexEquiv : Fin t ≃ J₁ := (Fintype.equivFin J₁).symm
  let rayEquiv : Fin s ≃ J₀ := (Fintype.equivFin J₀).symm
  let vertices : Fin t → Fin k → ℚ := fun i ↦ vertexℚ (vertexEquiv i)
  let rays : Fin s → Fin k → ℚ := fun i ↦ rayℚ (rayEquiv i)
  let vertexReal : J₁ → Fin k → ℝ := fun a i ↦ (vertexℚ a i : ℝ)
  let rayReal : J₀ → Fin k → ℝ := fun a i ↦ (rayℚ a i : ℝ)
  have hvertex_range :
      Set.range (fun i : Fin t ↦ fun u : Fin k ↦ (vertices i u : ℝ)) =
        Set.range vertexReal := by
    -- Reindex the finite positive-height columns onto a canonical `Fin` type.
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨vertexEquiv i, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨vertexEquiv.symm a, by simp [vertices, vertexReal]⟩
  have hray_range :
      Set.range (fun i : Fin s ↦ fun u : Fin k ↦ (rays i u : ℝ)) =
        Set.range rayReal := by
    -- Reindex the finite zero-height columns onto a canonical `Fin` type.
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨rayEquiv i, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨rayEquiv.symm a, by simp [rays, rayReal]⟩
  refine ⟨t, s, vertices, rays, ?_⟩
  ext x
  constructor
  · intro hx
    have hx_homogenized :
        Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
          primal_feasible_region
            (homogenized_polyhedron_matrix (A.map (Rat.castHom ℝ))
              (fun i ↦ (b i : ℝ))) 0 := by
      exact (mem_homogenized_polyhedron_cone_iff
        (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) x).2 hx
    have hx_matrix :
        Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
          ((matrix_cone (R.map (Rat.castHom ℝ)) :
            PointedCone ℝ (Fin (k + 1) → ℝ)) : Set _) := by
      rw [← hR_homogenized]
      exact hx_homogenized
    have hx_slice :
        x ∈ convexHull ℝ (Set.range vertexReal) + Conic.cone ℝ (Set.range rayReal) := by
      simpa [J₁, J₀, vertexℚ, rayℚ, vertexReal, rayReal] using
        (mem_columnCone_slice_one_iff
          (R.map (Rat.castHom ℝ)) hlast_nonneg (x := x)).1 hx_matrix
    simpa [Conic.finitelyGeneratedCone, hvertex_range, hray_range] using hx_slice
  · intro hx
    have hx_slice :
        x ∈ convexHull ℝ (Set.range vertexReal) + Conic.cone ℝ (Set.range rayReal) := by
      simpa [Conic.finitelyGeneratedCone, hvertex_range, hray_range] using hx
    have hx_slice_native :
        x ∈
          convexHull ℝ
              (Set.range fun a : J₁ ↦ fun i : Fin k ↦
                (R.map (Rat.castHom ℝ)) i.castSucc a.1 /
                  (R.map (Rat.castHom ℝ)) (Fin.last k) a.1) +
            Conic.cone ℝ
              (Set.range fun a : J₀ ↦ fun i : Fin k ↦
                (R.map (Rat.castHom ℝ)) i.castSucc a.1) := by
      -- Cast rational quotients before applying the real slice theorem in the reverse direction.
      simpa [vertexℚ, rayℚ, vertexReal, rayReal] using hx_slice
    have hx_matrix :
        Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
          ((matrix_cone (R.map (Rat.castHom ℝ)) :
            PointedCone ℝ (Fin (k + 1) → ℝ)) : Set _) := by
      simpa [J₁, J₀] using
        (mem_columnCone_slice_one_iff
          (R.map (Rat.castHom ℝ)) hlast_nonneg (x := x)).2 hx_slice_native
    have hx_homogenized :
        Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈
          primal_feasible_region
            (homogenized_polyhedron_matrix (A.map (Rat.castHom ℝ))
              (fun i ↦ (b i : ℝ))) 0 := by
      rw [hR_homogenized]
      exact hx_matrix
    exact (mem_homogenized_polyhedron_cone_iff
      (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) x).1 hx_homogenized

/-- A nonempty rational polyhedron is the Minkowski sum of a finite rational convex hull
and the cone of any prescribed finite integral family generating its recession cone. -/
lemma existsFlattenedRationalVertexPresentationCompatibleWithIntegralRays
    {k q : ℕ}
    {Pflat : Set (Fin k → ℝ)}
    (hPflat_rational : is_rational_polyhedron Pflat)
    (hPflat_nonempty : Set.Nonempty Pflat)
    (rays : Fin q → Fin k → ℤ)
    (hrec_integral :
      recessionCone ℝ Pflat =
        Conic.finitelyGeneratedCone (R := ℝ) (fun j : Fin q ↦ fun i : Fin k ↦ (rays j i : ℝ))) :
    ∃ t : ℕ, ∃ vℚ : Fin t → Fin k → ℚ,
      Pflat =
        convexHull ℝ (Set.range (fun i : Fin t ↦ fun u : Fin k ↦ (vℚ i u : ℝ))) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun j : Fin q ↦ fun i : Fin k ↦ (rays j i : ℝ)) := by
  rcases (is_rational_polyhedron_iff.mp hPflat_rational) with ⟨m, A, b, hPflat⟩
  rcases hPflat_rational.exists_vertex_ray_presentation with
    ⟨t, s, vertices, rationalRays, hrepr⟩
  have hPflat_nonempty' :
      Set.Nonempty
        (rational_matrix_polyhedron A b) := by
    -- Transport the supplied feasible point to the rational inequality presentation.
    rw [← hPflat]
    exact hPflat_nonempty
  have hrepr' :
      rational_matrix_polyhedron A b =
        convexHull ℝ
            (Set.range (fun i : Fin t ↦ fun u : Fin k ↦ (vertices i u : ℝ))) +
          Conic.finitelyGeneratedCone (R := ℝ)
            (fun j : Fin s ↦ fun i : Fin k ↦ (rationalRays j i : ℝ)) := by
    -- Transport the rational decomposition to the matrix inequality region.
    rw [← hPflat]
    exact hrepr
  have hgenerated_recession :
      recessionCone ℝ Pflat =
        Conic.finitelyGeneratedCone (R := ℝ)
          (fun j : Fin s ↦ fun i : Fin k ↦ (rationalRays j i : ℝ)) := by
    -- Identify the cone summand with the recession cone of the nonempty inequality region.
    rw [hPflat]
    exact polyhedron_recessionCone_eq_finitely_generated_cone
      (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))
      (fun i : Fin t ↦ fun u : Fin k ↦ (vertices i u : ℝ))
      (fun j : Fin s ↦ fun i : Fin k ↦ (rationalRays j i : ℝ))
      hPflat_nonempty' hrepr'
  have hcone_eq :
      Conic.finitelyGeneratedCone (R := ℝ)
          (fun j : Fin s ↦ fun i : Fin k ↦ (rationalRays j i : ℝ)) =
        Conic.finitelyGeneratedCone (R := ℝ)
          (fun j : Fin q ↦ fun i : Fin k ↦ (rays j i : ℝ)) := by
    -- Both finite cones are the recession cone of `Pflat`.
    exact hgenerated_recession.symm.trans hrec_integral
  refine ⟨t, vertices, ?_⟩
  -- Replace only the cone summand, retaining the rational vertex family.
  rw [← hcone_eq]
  exact hrepr

/-- If finitely many given rays generate the homogeneous directions of each block, every feasible block has a finite vertex presentation with exactly that ray cone. -/
lemma matrixPolyhedron_eq_convexHull_add_givenRayHull_of_nonempty
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (R : Fin k → Finset (Fin n → ℝ))
    (hR :
      ∀ i : Fin k,
        primal_feasible_region (A i) 0 =
          (PointedCone.hull ℝ (R i : Set (Fin n → ℝ)) :
            Set (Fin n → ℝ)))
    {i : Fin k}
    (hPi : (primal_feasible_region (A i) (b i)).Nonempty) :
    ∃ Vi : Finset (Fin n → ℝ),
      primal_feasible_region (A i) (b i) =
        convexHull ℝ (Vi : Set (Fin n → ℝ)) +
          (PointedCone.hull ℝ (R i : Set (Fin n → ℝ)) :
            Set (Fin n → ℝ)) := by
  classical
  obtain ⟨Q, hQ, q, rays, hsum⟩ :=
    is_polyhedron_iff_eq_polytope_add_finitely_generated_cone.mp ⟨m i, A i, b i, rfl⟩
  obtain ⟨p, vertices, rfl⟩ := Set.IsPolytope.exists_fin_convexHull Q hQ
  have hrec := polyhedron_recessionCone_eq_finitely_generated_cone
    (A i) (b i) vertices rays hPi hsum
  have hhom : recessionCone ℝ (primal_feasible_region (A i) (b i)) =
      primal_feasible_region (A i) 0 :=
    polyhedron_recessionCone_eq_homogeneous_solution_set (A i) (b i) hPi
  refine ⟨Finset.univ.image vertices, ?_⟩
  have hverts : (↑(Finset.univ.image vertices) : Set (Fin n → ℝ)) = Set.range vertices := by
    ext x
    simp
  rw [hverts, ← hR i, ← hhom, hrec]
  exact hsum
