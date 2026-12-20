/-
Project credit: https://github.com/TropicalFatFish/ReasBook-integer-programming
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import ReasLib.Optimization.FeasibleRegion
public import ReasLib.Optimization.IntegerProgramming.IntegralPolyhedron

public import ReasLib.Optimization.MixedInteger.Flattening
public import ReasLib.Optimization.IntegerProgramming.Representability
import ReasLib.Analysis.Convex.FinitelyGeneratedCone.Closed
import ReasLib.Analysis.Convex.MatrixPolyhedron.EncodingBounds
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
import ReasLib.Analysis.Convex.RecessionCone.BoundedSum
import ReasLib.Optimization.IntegerProgramming.ZeroOneCube
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Mixed-integer hulls of polyhedra

The mixed-integer hull is the convex hull of the feasible points whose first
coordinate block is integral. A rational mixed polyhedron equals its hull
exactly when every minimal face contains a mixed-integer point. Equivalently,
every attained linear maximum can be attained at a mixed-integer point.

The hull of a rational mixed polyhedron is rational polyhedral. For rational
constraint matrices with real right-hand sides, the hull is still a polyhedron.
In both settings, the recession cone is preserved when a mixed-integer point
exists.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 1.4, 4.1, and 4.8.
-/

public section

open scoped BigOperators IntegerVectorNotation Matrix Pointwise

variable {n p : ℕ}

/-- An extreme point of the convex hull of the mixed-integer points of a set
has an integer vector in its first coordinate block. -/
theorem MixedRealPoint.exists_int_fst_of_extremePoints_mixedIntegerHull
    {P : Set (MixedRealPoint n p)} {xy : MixedRealPoint n p}
    (hxy : xy ∈ (convexHull ℝ (mixed_integer_points P)).extremePoints ℝ) :
    ∃ x : Fin n → ℤ, xy.1 = fun i ↦ (x i : ℝ) :=
  mem_mixed_integer_lattice_exists_iff.mp
    (mem_mixed_integer_points_iff.mp (extremePoints_convexHull_subset hxy)).2

/-- A rational mixed polyhedron equals the convex hull of its mixed-integer points if and
only if every minimal face contains a mixed-integer point. -/
theorem mixed_integer_hull_eq_iff_minimal_faces_contain_mixed_integer_point
    (P : Set (MixedRealPoint n p))
    (hP : is_rational_mixed_polyhedron P) :
    P = convexHull ℝ (mixed_integer_points P) ↔
      ∀ F : Set (MixedRealPoint n p), IsMinimalFaceOf ℝ P F →
        ∃ xy : MixedRealPoint n p, xy ∈ F ∧ xy ∈ mixed_integer_points P := by
  constructor
  · intro hHull F hF
    -- Extremality prevents a convex combination of generators outside `F` from entering `F`.
    obtain ⟨q, hqF⟩ := hF.nonempty
    have hqHull : q ∈ convexHull ℝ (mixed_integer_points P) := by
      rw [← hHull]
      exact hF.isExtreme.subset hqF
    by_contra hNoPoint
    have hgeneratorsOutside : mixed_integer_points P ⊆ P \ F := by
      intro xy hxy
      refine ⟨(mem_mixed_integer_points_iff.mp hxy).1, ?_⟩
      intro hxyF
      exact hNoPoint ⟨xy, hxyF, hxy⟩
    have hPconvex : Convex ℝ P := by
      rw [hHull]
      exact convex_convexHull ℝ (mixed_integer_points P)
    have houtside : q ∈ P \ F :=
      convexHull_min hgeneratorsOutside (hF.isExtreme.convex_sdiff hPconvex) hqHull
    exact houtside.2 hqF
  · intro hfaces
    let e : MixedRealPoint n p ≃ₗ[ℝ] (Fin (n + p) → ℝ) :=
      (Fin.appendEquiv n p).toLinearEquiv isLinearMap_appendEquiv
    let Q : Set (Fin (n + p) → ℝ) := e '' P
    let X : Set (Fin (n + p) → ℝ) := e '' mixed_integer_points P
    have hXQ : X ⊆ Q := by
      rintro _ ⟨xy, hxy, rfl⟩
      exact ⟨xy, (mem_mixed_integer_points_iff.mp hxy).1, rfl⟩
    have hfaceCoverage : ∀ F, IsMinimalFaceOf ℝ Q F → ∃ x, x ∈ X ∧ x ∈ F := by
      intro F hF
      let G : Set (MixedRealPoint n p) := e.symm '' F
      have hImageG : e '' G = F := by
        ext u
        simp [G]
      have hG : IsMinimalFaceOf ℝ P G := by
        apply (e.isMinimalFaceOf_image_iff P G).mp
        rwa [hImageG]
      obtain ⟨xy, hxyG, hxyMixed⟩ := hfaces G hG
      have hexyF : e xy ∈ F := by
        rw [← hImageG]
        exact ⟨xy, hxyG, rfl⟩
      exact ⟨e xy, ⟨xy, hxyMixed, rfl⟩, hexyF⟩
    have htranslate : ∀ x ∈ X, ∀ z : Fin (n + p) → ℤ,
        (fun i ↦ (z i : ℝ)) ∈ recessionCone ℝ Q →
          ∀ a : ℕ, x + (a : ℝ) • (fun i ↦ (z i : ℝ)) ∈ X := by
      intro x hx z hz a
      have hxDescription :
          x ∈ (Fin.appendEquiv n p) '' P ∧
            (fun i : Fin n ↦ x (Fin.castAdd p i)) ∈ ℤ^n := by
        exact mem_flattened_mixed_integer_points_iff.mp hx
      apply mem_flattened_mixed_integer_points_iff.mpr
      constructor
      · exact (mem_recessionCone_iff.mp hz) hxDescription.1 a (Nat.cast_nonneg _)
      · rcases mem_integerVectors_iff.mp hxDescription.2 with ⟨u, hu⟩
        refine mem_integerVectors_iff.mpr
          ⟨fun i ↦ u i + (a : ℤ) * z (Fin.castAdd p i), ?_⟩
        funext i
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hu i
    have hQeq : Q = convexHull ℝ X :=
      is_rational_polyhedron.eq_convexHull_of_intTranslations
        Q X hP hXQ hfaceCoverage htranslate
    -- Injectivity of flattening transports the flat convex-hull equality back to the product.
    apply e.injective.image_injective
    have hImageHull := isLinearMap_appendEquiv.image_convexHull
      (mixed_integer_points P)
    exact hQeq.trans hImageHull.symm

/-- A rational mixed polyhedron equals the convex hull of its mixed-integer points if and
only if every attained maximum of a real linear objective is attained at a mixed-integer point. -/
theorem mixed_integer_hull_eq_iff_linear_maxima_attained_by_mixed_integer_points
    (P : Set (MixedRealPoint n p))
    (hP : is_rational_mixed_polyhedron P) :
    P = convexHull ℝ (mixed_integer_points P) ↔
      ∀ (c : Fin n → ℝ) (h : Fin p → ℝ) (z : ℝ),
        IsGreatest (mixed_linear_objective c h '' P) z →
          ∃ xy : MixedRealPoint n p,
            xy ∈ mixed_integer_points P ∧ mixed_linear_objective c h xy = z := by
  constructor
  · intro hHull c h z hz
    -- Flatten the objective and transfer greatest-element attainment from a convex hull.
    let e : MixedRealPoint n p ≃ₗ[ℝ] (Fin (n + p) → ℝ) :=
      (Fin.appendEquiv n p).toLinearEquiv isLinearMap_appendEquiv
    let a : Fin (n + p) → ℝ := Fin.append c h
    have hObjectiveImage (T : Set (MixedRealPoint n p)) :
        mixed_linear_objective c h '' T = (fun u ↦ a ⬝ᵥ u) '' (e '' T) := by
      ext z'
      constructor
      · rintro ⟨xy, hxyT, rfl⟩
        refine ⟨e xy, ⟨xy, hxyT, rfl⟩, ?_⟩
        exact MixedRealPoint.append_dotProduct_eq_mixed_linear_objective c h xy
      · rintro ⟨_, ⟨xy, hxyT, rfl⟩, rfl⟩
        exact ⟨xy, hxyT, (MixedRealPoint.append_dotProduct_eq_mixed_linear_objective c h xy).symm⟩
    have hzHull :
        IsGreatest (mixed_linear_objective c h '' convexHull ℝ (mixed_integer_points P)) z := by
      rwa [← hHull]
    have hFlatHull :
        e '' convexHull ℝ (mixed_integer_points P) =
          convexHull ℝ (e '' mixed_integer_points P) := by
      exact isLinearMap_appendEquiv.image_convexHull (mixed_integer_points P)
    have hzFlatHull :
        IsGreatest ((fun u ↦ a ⬝ᵥ u) '' convexHull ℝ (e '' mixed_integer_points P)) z := by
      rw [← hFlatHull, ← hObjectiveImage]
      exact hzHull
    have hzFlatPoints :
        IsGreatest ((fun u ↦ a ⬝ᵥ u) '' (e '' mixed_integer_points P)) z :=
      (dotProduct_isGreatest_image_convexHull_iff z).mpr hzFlatHull
    have hzMixedPoints : IsGreatest (mixed_linear_objective c h '' mixed_integer_points P) z := by
      rwa [hObjectiveImage]
    rcases hzMixedPoints.1 with ⟨xy, hxy, hxyValue⟩
    exact ⟨xy, hxy, hxyValue⟩
  · intro hmaxima
    -- It suffices to meet each minimal face; flattening exposes it by an ordinary dot product.
    apply
      (mixed_integer_hull_eq_iff_minimal_faces_contain_mixed_integer_point P hP).mpr
    intro F hF
    let e : MixedRealPoint n p ≃ₗ[ℝ] (Fin (n + p) → ℝ) :=
      (Fin.appendEquiv n p).toLinearEquiv isLinearMap_appendEquiv
    let Q : Set (Fin (n + p) → ℝ) := e '' P
    let Fflat : Set (Fin (n + p) → ℝ) := e '' F
    have hFflat : IsMinimalFaceOf ℝ Q Fflat := by
      exact (e.isMinimalFaceOf_image_iff P F).mpr hF
    have hQ : is_rational_polyhedron Q := by
      exact hP
    rcases hQ with ⟨m, A, b, hQeq⟩
    have hFflatPoly :
        IsMinimalFaceOf ℝ
          (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) Fflat := by
      change IsMinimalFaceOf ℝ (rational_matrix_polyhedron A b) Fflat
      rwa [← hQeq]
    have hFexposed : IsExposed ℝ Q Fflat := by
      rw [hQeq]
      exact minimal_face_isExposed_of_polyhedron
        (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) Fflat hFflatPoly
    obtain ⟨xyF, hxyF⟩ := hF.nonempty
    have hexyF : e xyF ∈ Fflat := ⟨xyF, hxyF, rfl⟩
    obtain ⟨l, hFflatEq⟩ := hFexposed ⟨e xyF, hexyF⟩
    obtain ⟨a, ha⟩ := strongDual_eq_dotProduct_fin l
    let c : Fin n → ℝ := fun i ↦ a (Fin.castAdd p i)
    let h : Fin p → ℝ := fun i ↦ a (Fin.natAdd n i)
    have hAppend : Fin.append c h = a := by
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [c]
      · intro j
        simp [h]
    have hObjective (xy : MixedRealPoint n p) :
        mixed_linear_objective c h xy = a ⬝ᵥ e xy := by
      rw [← MixedRealPoint.append_dotProduct_eq_mixed_linear_objective, hAppend]
      rfl
    have hexyFDescription :
        e xyF ∈ {u : Fin (n + p) → ℝ | u ∈ Q ∧ ∀ v ∈ Q, l v ≤ l u} := by
      rw [← hFflatEq]
      exact hexyF
    have hxFmax :
        IsGreatest (mixed_linear_objective c h '' P)
          (mixed_linear_objective c h xyF) := by
      refine ⟨⟨xyF, hF.isExtreme.subset hxyF, rfl⟩, ?_⟩
      rintro _ ⟨xy, hxyP, rfl⟩
      calc
        mixed_linear_objective c h xy = a ⬝ᵥ e xy := hObjective xy
        _ = l (e xy) := (ha (e xy)).symm
        _ ≤ l (e xyF) := hexyFDescription.2 (e xy) ⟨xy, hxyP, rfl⟩
        _ = a ⬝ᵥ e xyF := ha (e xyF)
        _ = mixed_linear_objective c h xyF := (hObjective xyF).symm
    obtain ⟨xy, hxyMixed, hxyValue⟩ :=
      hmaxima c h (mixed_linear_objective c h xyF) hxFmax
    have hexyQ : e xy ∈ Q :=
      ⟨xy, (mem_mixed_integer_points_iff.mp hxyMixed).1, rfl⟩
    have hexyBound : ∀ v ∈ Q, l v ≤ l (e xy) := by
      intro v hvQ
      rcases hvQ with ⟨y, hyP, rfl⟩
      have hyBound := hxFmax.2
        ⟨y, hyP, rfl⟩
      calc
        l (e y) = a ⬝ᵥ e y := ha (e y)
        _ = mixed_linear_objective c h y := (hObjective y).symm
        _ ≤ mixed_linear_objective c h xyF := hyBound
        _ = mixed_linear_objective c h xy := hxyValue.symm
        _ = a ⬝ᵥ e xy := hObjective xy
        _ = l (e xy) := (ha (e xy)).symm
    have hexyFlat : e xy ∈ Fflat := by
      rw [hFflatEq]
      exact ⟨hexyQ, hexyBound⟩
    rcases hexyFlat with ⟨xy', hxy'F, hxy'⟩
    have hxyEq : xy' = xy := e.injective hxy'
    exact ⟨xy, hxyEq ▸ hxy'F, hxyMixed⟩


/-- A nonempty rational mixed polyhedron has a flattened rational presentation whose homogeneous system describes its recession cone. -/
private lemma exists_flattened_recession_system_of_nonempty
    {P : Set (MixedRealPoint n p)}
    (hP : is_rational_mixed_polyhedron P)
    (hP_nonempty : Set.Nonempty P) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin (n + p)) ℚ, ∃ b : Fin m → ℚ,
      ((Fin.appendEquiv n p) '' P) =
        primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) ∧
      recessionCone ℝ ((Fin.appendEquiv n p) '' P) =
        {r : Fin (n + p) → ℝ | (A.map (Rat.castHom ℝ)) *ᵥ r ≤ 0} := by
  let Pflat : Set (Fin (n + p) → ℝ) := (Fin.appendEquiv n p) '' P
  have hPflat : is_rational_polyhedron Pflat := by
    simpa [Pflat] using! hP
  rcases hPflat with ⟨m, A, b, hPflat_eq⟩
  have hPflat_nonempty : Set.Nonempty Pflat := by
    rcases hP_nonempty with ⟨xy, hxy⟩
    exact ⟨Fin.appendEquiv n p xy, ⟨xy, hxy, rfl⟩⟩
  have hrec_hom :
      recessionCone ℝ Pflat =
        {r : Fin (n + p) → ℝ | (A.map (Rat.castHom ℝ)) *ᵥ r ≤ 0} := by
    -- Route correction: pin down the recession cone first, before any truncation or vertex work.
    calc
      recessionCone ℝ Pflat
          = recessionCone ℝ
              (primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))) := by
                exact congrArg (recessionCone ℝ) hPflat_eq
      _ = {r : Fin (n + p) → ℝ | (A.map (Rat.castHom ℝ)) *ᵥ r ≤ 0} := by
            exact
              polyhedron_recessionCone_eq_homogeneous_solution_set
                (A.map (Rat.castHom ℝ))
                (fun i ↦ (b i : ℝ))
                (by simpa [hPflat_eq] using! hPflat_nonempty)
  exact ⟨m, A, b, hPflat_eq, by simpa [Pflat] using hrec_hom⟩

/-- A mixed-integer feasible point suffices for the flattened homogeneous recession system. -/
private lemma exists_flattened_recession_system
    {P : Set (MixedRealPoint n p)}
    (hP : is_rational_mixed_polyhedron P)
    (hS_nonempty : Set.Nonempty (mixed_integer_points P)) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin (n + p)) ℚ, ∃ b : Fin m → ℚ,
      ((Fin.appendEquiv n p) '' P) =
        primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) ∧
      recessionCone ℝ ((Fin.appendEquiv n p) '' P) =
        {r : Fin (n + p) → ℝ | (A.map (Rat.castHom ℝ)) *ᵥ r ≤ 0} := by
  -- Forget the integrality condition to recover the feasible base point needed by Proposition 3.15.
  exact
    exists_flattened_recession_system_of_nonempty
      (P := P) hP (nonempty_of_mixed_integer_points_nonempty (P := P) hS_nonempty)

/-- Flattened mixed-integer points belong to the flattened ambient set. -/
private lemma flattened_mixed_integer_points_subset
    {P : Set (MixedRealPoint n p)} :
    (Fin.appendEquiv n p '' mixed_integer_points P) ⊆ (Fin.appendEquiv n p '' P) := by
  intro u hu
  -- Forget the first-block integrality condition in the flattened membership test.
  exact (mem_flattened_mixed_integer_points_iff (P := P) (u := u)).1 hu |>.1

/-- The mixed-integer hull of a rational mixed polyhedron is a rational mixed polyhedron. -/
theorem mixed_integer_hull_is_rational_mixed_polyhedron
    (P : Set (MixedRealPoint n p))
    (hP : is_rational_mixed_polyhedron P) :
    is_rational_mixed_polyhedron (convexHull ℝ (mixed_integer_points P)) := by
  -- The source proof works on the flattened set in `ℝ^(n + p)`.
  change is_rational_polyhedron ((Fin.appendEquiv n p) '' convexHull ℝ (mixed_integer_points P))
  rw [appendEquiv_image_convexHull]
  -- Route correction: split off the empty case first so the remaining blocker is only the
  -- nonempty Meyer truncation argument in flattened coordinates.
  by_cases hS_nonempty : Set.Nonempty (mixed_integer_points P)
  · rcases mixed_integer_points_eq_iUnion_rational_polytopes_add_intcone
        (P := P) hP with ⟨k, q, P', r, hP', hS_repr⟩
    let U : Set (Fin (n + p) → ℝ) := ⋃ i : Fin k, Fin.appendEquiv n p '' P' i
    let raysInt : Fin q → Fin (n + p) → ℤ := fun j ↦ Fin.append (r j).1 (r j).2
    have hS_flat :
        (Fin.appendEquiv n p '' mixed_integer_points P) = U + integral_intcone raysInt := by
      calc
        (Fin.appendEquiv n p '' mixed_integer_points P)
            = Fin.appendEquiv n p '' ((⋃ i : Fin k, P' i) + mixed_integer_intcone r) := by
                rw [hS_repr]
        _ = U + integral_intcone raysInt := by
              simpa [U, raysInt] using
                appendEquiv_image_iUnion_add_mixed_integer_intcone
                  (n := n) (p := p) P' r
    have hU_rational :
        (convexHull ℝ U).IsRationalPolytope := by
      refine Set.IsRationalPolytope.convexHull_iUnion
        (Q := fun i : Fin k ↦ Fin.appendEquiv n p '' P' i) ?_
      intro i
      simpa [U, is_mixed_rational_polytope] using hP' i
    rcases hU_rational with ⟨t, vertices, hvertices⟩
    let raysQ : Fin q → Fin (n + p) → ℚ := fun j i ↦ (raysInt j i : ℚ)
    let L : ℕ :=
      max
        ((Finset.univ : Finset (Fin t)).sup fun i ↦ EncodingSize.rationalVector (vertices i))
        ((Finset.univ : Finset (Fin q)).sup fun j ↦ EncodingSize.rationalVector (raysQ j))
    have hvertices_bound :
        ∀ i : Fin t, EncodingSize.rationalVector (vertices i) ≤ L := by
      intro i
      have hi :
          EncodingSize.rationalVector (vertices i) ≤
            (Finset.univ : Finset (Fin t)).sup
              (fun j ↦ EncodingSize.rationalVector (vertices j)) :=
        by simpa using
          (Finset.le_sup (s := (Finset.univ : Finset (Fin t)))
            (f := fun j ↦ EncodingSize.rationalVector (vertices j))
            (b := i)
            (by simp))
      exact le_trans hi (Nat.le_max_left _ _)
    have hrays_bound :
        ∀ j : Fin q, EncodingSize.rationalVector (raysQ j) ≤ L := by
      intro j
      have hj :
          EncodingSize.rationalVector (raysQ j) ≤
            (Finset.univ : Finset (Fin q)).sup
              (fun t ↦ EncodingSize.rationalVector (raysQ t)) :=
        by simpa using
          (Finset.le_sup (s := (Finset.univ : Finset (Fin q)))
            (f := fun t ↦ EncodingSize.rationalVector (raysQ t))
            (b := j)
            (by simp))
      exact le_trans hj (Nat.le_max_right _ _)
    rcases EncodingSize.exists_bounded_hrep
        vertices raysQ L hvertices_bound hrays_bound with
      ⟨π, m, A, b, hrepr, _, _⟩
    refine ⟨m, A, b, ?_⟩
    calc
      convexHull ℝ (Fin.appendEquiv n p '' mixed_integer_points P)
          = convexHull ℝ (U + integral_intcone raysInt) := by rw [hS_flat]
      _ = convexHull ℝ U + convexHull ℝ (integral_intcone raysInt) := by
            rw [convexHull_add]
      _ = convexHull ℝ (Set.range fun i : Fin t ↦ fun u : Fin (n + p) ↦ (vertices i u : ℝ)) +
            convexHull ℝ (integral_intcone raysInt) := by
              rw [hvertices]
      _ = convexHull ℝ (Set.range fun i : Fin t ↦ fun u : Fin (n + p) ↦ (vertices i u : ℝ)) +
            Conic.finitelyGeneratedCone (R := ℝ)
              (fun j : Fin q ↦ fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) := by
              rw [integral_intcone.convexHull_eq_finitelyGeneratedCone]
      _ = rational_matrix_polyhedron A b := by
            simpa [raysQ, raysInt, Conic.finitelyGeneratedCone] using hrepr
  · have hS_empty : mixed_integer_points P = ∅ := Set.not_nonempty_iff_eq_empty.mp hS_nonempty
    -- The empty mixed-integer hull is handled by an explicit rational witness for `∅`.
    simpa [hS_empty] using (is_rational_polyhedron_empty (k := n + p))

/-- The mixed-integer hull of a rational mixed polyhedron admits a presentation by
rational constraint matrices and a rational right-hand side. -/
theorem exists_rational_mixed_integer_hull
    (P : Set (MixedRealPoint n p))
    (hP : is_rational_mixed_polyhedron P) :
    ∃ m : ℕ,
      ∃ A : Matrix (Fin m) (Fin n) ℚ,
        ∃ G : Matrix (Fin m) (Fin p) ℚ,
          ∃ b : Fin m → ℚ,
            convexHull ℝ (mixed_integer_points P) = rational_mixed_polyhedron A G b := by
  simpa [is_rational_mixed_polyhedron_iff] using
    mixed_integer_hull_is_rational_mixed_polyhedron P hP

/-- The convex hull of the feasible mixed-integer points of a rational system
`A x + G y ≤ b` with both blocks nonnegative is a rational mixed polyhedron. -/
theorem nonnegative_rational_mixed_integer_hull_is_rational_mixed_polyhedron
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) :
    is_rational_mixed_polyhedron
      (convexHull ℝ (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b))) :=
  mixed_integer_hull_is_rational_mixed_polyhedron _
    (nonnegative_rational_mixed_polyhedron_is_rational_mixed_polyhedron A G b)

/-- The convex hull of the nonnegative rational mixed-integer feasible set has a
presentation by two rational constraint matrices and a rational right-hand side. -/
theorem nonnegative_rational_mixed_integer_hull_has_rational_presentation
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) :
    ∃ m' : ℕ,
      ∃ A' : Matrix (Fin m') (Fin n) ℚ,
        ∃ G' : Matrix (Fin m') (Fin p) ℚ,
          ∃ b' : Fin m' → ℚ,
            convexHull ℝ (mixed_integer_points (nonnegative_rational_mixed_polyhedron A G b)) =
              rational_mixed_polyhedron A' G' b' :=
  is_rational_mixed_polyhedron_iff.mp
    (nonnegative_rational_mixed_integer_hull_is_rational_mixed_polyhedron A G b)

/-- A rational mixed polyhedron with a mixed-integer point has the same recession cone
as its mixed-integer hull. -/
theorem mixed_integer_hull_recessionCone_eq
    (P : Set (MixedRealPoint n p))
    (hP : is_rational_mixed_polyhedron P)
    (hS_nonempty : Set.Nonempty (mixed_integer_points P)) :
    recessionCone ℝ (convexHull ℝ (mixed_integer_points P)) = recessionCone ℝ P := by
  let Sflat : Set (Fin (n + p) → ℝ) := (Fin.appendEquiv n p) '' mixed_integer_points P
  let Pflat : Set (Fin (n + p) → ℝ) := (Fin.appendEquiv n p) '' P
  rcases hS_nonempty with ⟨xy₀, hxy₀⟩
  let x₀ : Fin (n + p) → ℝ := Fin.appendEquiv n p xy₀
  have hx₀Sflat : x₀ ∈ Sflat := by
    exact ⟨xy₀, hxy₀, rfl⟩
  have hx₀Pflat : x₀ ∈ Pflat := flattened_mixed_integer_points_subset hx₀Sflat
  have hx₀Int :
      (fun i : Fin n ↦ x₀ (Fin.castAdd p i)) ∈ integerVectors n := by
    exact (mem_flattened_mixed_integer_points_iff (P := P) (u := x₀)).1 hx₀Sflat |>.2
  rcases exists_flattened_recession_system (P := P) hP ⟨xy₀, hxy₀⟩ with
    ⟨mP, AP, bP, hPflat_eq, -⟩
  have hPflat_nonempty :
      Set.Nonempty (primal_feasible_region (AP.map (Rat.castHom ℝ)) (fun i ↦ (bP i : ℝ))) := by
    have hx : x₀ ∈ (Fin.appendEquiv n p '' P) := by
      simpa [Pflat] using hx₀Pflat
    rw [hPflat_eq] at hx
    exact ⟨x₀, hx⟩
  rcases mixed_integer_points_eq_iUnion_rational_polytopes_add_intcone
      (P := P) hP with ⟨k, q, P', r, hP', hS_repr⟩
  let U : Set (Fin (n + p) → ℝ) := ⋃ i : Fin k, (Fin.appendEquiv n p) '' P' i
  let raysInt : Fin q → Fin (n + p) → ℤ := fun j ↦ Fin.append (r j).1 (r j).2
  have hSflat :
      Sflat = U + integral_intcone raysInt := by
    have hSflat_image :
        Sflat = (Fin.appendEquiv n p) '' ((⋃ i : Fin k, P' i) + mixed_integer_intcone r) := by
      simpa [Sflat] using congrArg (fun T ↦ (Fin.appendEquiv n p) '' T) hS_repr
    calc
      Sflat = (Fin.appendEquiv n p) '' ((⋃ i : Fin k, P' i) + mixed_integer_intcone r) := hSflat_image
      _ = U + integral_intcone raysInt := by
            simpa [Sflat, U, raysInt] using
              appendEquiv_image_iUnion_add_mixed_integer_intcone (n := n) (p := p) P' r
  have hU_rational :
      (convexHull ℝ U).IsRationalPolytope := by
    refine Set.IsRationalPolytope.convexHull_iUnion
      (Q := fun i : Fin k ↦ (Fin.appendEquiv n p) '' P' i) ?_
    intro i
    simpa [is_mixed_rational_polytope] using hP' i
  rcases hU_rational with ⟨t, vertices, hvertices⟩
  have hHull_rational :
      is_rational_polyhedron (convexHull ℝ Sflat) := by
    simpa [is_rational_mixed_polyhedron, Sflat, appendEquiv_image_convexHull] using
      mixed_integer_hull_is_rational_mixed_polyhedron (n := n) (p := p) P hP
  rcases hHull_rational with ⟨mH, AH, bH, hHull_eq⟩
  have hHull_nonempty :
      Set.Nonempty (primal_feasible_region (AH.map (Rat.castHom ℝ)) (fun i ↦ (bH i : ℝ))) := by
    have hx : x₀ ∈ convexHull ℝ Sflat := subset_convexHull ℝ Sflat hx₀Sflat
    rw [hHull_eq] at hx
    exact ⟨x₀, hx⟩
  have hHull_eq_poly :
      convexHull ℝ Sflat = primal_feasible_region (AH.map (Rat.castHom ℝ)) (fun i ↦ (bH i : ℝ)) := by
    simpa [Sflat] using! hHull_eq
  have hPflat_eq_poly :
      Pflat = primal_feasible_region (AP.map (Rat.castHom ℝ)) (fun i ↦ (bP i : ℝ)) := by
    simpa [Pflat] using hPflat_eq
  have hHull_repr :
      primal_feasible_region (AH.map (Rat.castHom ℝ)) (fun i ↦ (bH i : ℝ)) =
        convexHull ℝ (Set.range fun i : Fin t ↦ fun u : Fin (n + p) ↦ (vertices i u : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ)
            (fun j : Fin q ↦ fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) := by
    calc
      primal_feasible_region (AH.map (Rat.castHom ℝ)) (fun i ↦ (bH i : ℝ))
          = convexHull ℝ Sflat := hHull_eq.symm
      _ = convexHull ℝ (U + integral_intcone raysInt) := by rw [hSflat]
      _ = convexHull ℝ U + convexHull ℝ (integral_intcone raysInt) := by
            rw [convexHull_add]
      _ = convexHull ℝ (Set.range fun i : Fin t ↦ fun u : Fin (n + p) ↦ (vertices i u : ℝ)) +
            convexHull ℝ (integral_intcone raysInt) := by
              rw [hvertices]
      _ = convexHull ℝ (Set.range fun i : Fin t ↦ fun u : Fin (n + p) ↦ (vertices i u : ℝ)) +
            Conic.finitelyGeneratedCone (R := ℝ)
              (fun j : Fin q ↦ fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) := by
              rw [integral_intcone.convexHull_eq_finitelyGeneratedCone]
  have hHull_rec :
      recessionCone ℝ (convexHull ℝ Sflat) =

          (Conic.finitelyGeneratedCone (R := ℝ)
            (fun j : Fin q ↦ fun u : Fin (n + p) ↦ (raysInt j u : ℝ))) := by
    calc
      recessionCone ℝ (convexHull ℝ Sflat)
          = recessionCone ℝ
              (primal_feasible_region (AH.map (Rat.castHom ℝ)) (fun i ↦ (bH i : ℝ))) := by
                rw [hHull_eq_poly]
      _ =
            (Conic.finitelyGeneratedCone (R := ℝ)
              (fun j : Fin q ↦ fun u : Fin (n + p) ↦ (raysInt j u : ℝ))) := by
            exact
              polyhedron_recessionCone_eq_finitely_generated_cone
                (AH.map (Rat.castHom ℝ))
                (fun i ↦ (bH i : ℝ))
                (fun i : Fin t ↦ fun u : Fin (n + p) ↦ (vertices i u : ℝ))
                (fun j : Fin q ↦ fun u : Fin (n + p) ↦ (raysInt j u : ℝ))
                hHull_nonempty
                hHull_repr
  have hraysInt_mem_Pflat :
      ∀ j : Fin q,
        (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈ recessionCone ℝ Pflat := by
    intro j
    rcases Set.mem_add.1 (by simpa [hSflat] using hx₀Sflat) with ⟨u₀, hu₀, c₀, hc₀, hx₀_eq⟩
    have hx₀_poly :
        x₀ ∈ primal_feasible_region (AP.map (Rat.castHom ℝ)) (fun i ↦ (bP i : ℝ)) := by
      have hx : x₀ ∈ (Fin.appendEquiv n p '' P) := by
        simpa [Pflat] using hx₀Pflat
      rw [hPflat_eq] at hx
      exact hx
    have htranslate :
        ∀ t : ℕ,
          x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈
            primal_feasible_region (AP.map (Rat.castHom ℝ)) (fun i ↦ (bP i : ℝ)) := by
      intro t
      have hc₀' :
          c₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈ integral_intcone raysInt := by
        exact
          integral_intcone.add_mem
            hc₀
            (integral_intcone.nat_smul_generator_mem raysInt j t)
      have hx_translate :
          x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈ U + integral_intcone raysInt := by
        refine Set.mem_add.2 ⟨u₀, hu₀, c₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)),
          hc₀', ?_⟩
        rw [← hx₀_eq]
        simpa [add_assoc]
      have hx_translate_Sflat :
          x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈ Sflat := by
        simpa [hSflat] using hx_translate
      have hx_translate_Pflat :
          x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈ Pflat :=
        flattened_mixed_integer_points_subset (P := P) hx_translate_Sflat
      have hx : x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈ (Fin.appendEquiv n p '' P) := by
        simpa [Pflat] using hx_translate_Pflat
      rw [hPflat_eq] at hx
      exact hx
    have hrec_poly :
        (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈
          recessionCone ℝ (primal_feasible_region (AP.map (Rat.castHom ℝ)) (fun i ↦ (bP i : ℝ))) := by
      exact
        mem_recessionCone_of_natTranslateMem
          (AP.map (Rat.castHom ℝ))
          (fun i ↦ (bP i : ℝ))
          hx₀_poly
          htranslate
    have hrec_image :
        (fun u : Fin (n + p) ↦ (raysInt j u : ℝ)) ∈ recessionCone ℝ ((Fin.appendEquiv n p) '' P) := by
      rw [hPflat_eq]
      exact hrec_poly
    simpa [Pflat] using hrec_image
  have hHull_subset_Pflat :
      recessionCone ℝ (convexHull ℝ Sflat) ⊆ recessionCone ℝ Pflat := by
    rw [hHull_rec]
    change PointedCone.hull ℝ (Set.range (fun j ↦ fun u ↦ (raysInt j u : ℝ))) ≤ recessionPointedCone ℝ Pflat
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hraysInt_mem_Pflat j
  rcases exists_flattened_ambient_integral_decomposition (P := P) hP with
    ⟨kP, qP, Qflat, raysP, hQflat, hPflat_decomp⟩
  have hQflat_rational :
      (convexHull ℝ (⋃ i : Fin kP, Qflat i)).IsRationalPolytope := by
    exact Set.IsRationalPolytope.convexHull_iUnion Qflat hQflat
  rcases hQflat_rational with ⟨tP, verticesP, hverticesP⟩
  have hPflat_decomp_eq :
      Pflat = (⋃ i : Fin kP, Qflat i) + integral_intcone raysP := by
    simpa [Pflat] using hPflat_decomp
  have hPflat_convex : Convex ℝ Pflat := by
    rw [hPflat_eq_poly]
    exact convex_primal_feasible_region _ _
  have hPflat_repr :
      primal_feasible_region (AP.map (Rat.castHom ℝ)) (fun i ↦ (bP i : ℝ)) =
        convexHull ℝ (Set.range fun i : Fin tP ↦ fun u : Fin (n + p) ↦ (verticesP i u : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ)
            (fun j : Fin qP ↦ fun u : Fin (n + p) ↦ (raysP j u : ℝ)) := by
    have hdecomp_convex :
        Convex ℝ ((⋃ i : Fin kP, Qflat i) + integral_intcone raysP) := by
      simpa [hPflat_decomp_eq] using hPflat_convex
    calc
      primal_feasible_region (AP.map (Rat.castHom ℝ)) (fun i ↦ (bP i : ℝ)) = Pflat := by
        exact hPflat_eq_poly.symm
      _ = (⋃ i : Fin kP, Qflat i) + integral_intcone raysP := hPflat_decomp_eq
      _ = convexHull ℝ ((⋃ i : Fin kP, Qflat i) + integral_intcone raysP) := by
            symm
            exact hdecomp_convex.convexHull_eq
      _ = convexHull ℝ (⋃ i : Fin kP, Qflat i) + convexHull ℝ (integral_intcone raysP) := by
            rw [convexHull_add]
      _ = convexHull ℝ (Set.range fun i : Fin tP ↦ fun u : Fin (n + p) ↦ (verticesP i u : ℝ)) +
            convexHull ℝ (integral_intcone raysP) := by
              rw [hverticesP]
      _ = convexHull ℝ (Set.range fun i : Fin tP ↦ fun u : Fin (n + p) ↦ (verticesP i u : ℝ)) +
            Conic.finitelyGeneratedCone (R := ℝ)
              (fun j : Fin qP ↦ fun u : Fin (n + p) ↦ (raysP j u : ℝ)) := by
              rw [integral_intcone.convexHull_eq_finitelyGeneratedCone]
  have hP_rec :
      recessionCone ℝ Pflat =

          (Conic.finitelyGeneratedCone (R := ℝ)
            (fun j : Fin qP ↦ fun u : Fin (n + p) ↦ (raysP j u : ℝ))) := by
    calc
      recessionCone ℝ Pflat
          = recessionCone ℝ
              (primal_feasible_region (AP.map (Rat.castHom ℝ)) (fun i ↦ (bP i : ℝ))) := by
                rw [hPflat_eq_poly]
      _ =
            (Conic.finitelyGeneratedCone (R := ℝ)
              (fun j : Fin qP ↦ fun u : Fin (n + p) ↦ (raysP j u : ℝ))) := by
            exact
              polyhedron_recessionCone_eq_finitely_generated_cone
                (AP.map (Rat.castHom ℝ))
                (fun i ↦ (bP i : ℝ))
                (fun i : Fin tP ↦ fun u : Fin (n + p) ↦ (verticesP i u : ℝ))
                (fun j : Fin qP ↦ fun u : Fin (n + p) ↦ (raysP j u : ℝ))
                hPflat_nonempty
                hPflat_repr
  have hraysP_mem_hull :
      ∀ j : Fin qP,
        (fun u : Fin (n + p) ↦ (raysP j u : ℝ)) ∈ recessionCone ℝ (convexHull ℝ Sflat) := by
    intro j
    have hjP :
        (fun u : Fin (n + p) ↦ (raysP j u : ℝ)) ∈ recessionCone ℝ Pflat := by
      rw [hP_rec]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hx₀_hull_poly :
        x₀ ∈ primal_feasible_region (AH.map (Rat.castHom ℝ)) (fun i ↦ (bH i : ℝ)) := by
      have hx : x₀ ∈ convexHull ℝ Sflat := subset_convexHull ℝ Sflat hx₀Sflat
      rw [hHull_eq] at hx
      exact hx
    have htranslate :
        ∀ t : ℕ,
          x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysP j u : ℝ)) ∈
            primal_feasible_region (AH.map (Rat.castHom ℝ)) (fun i ↦ (bH i : ℝ)) := by
      intro t
      have hP_translate :
          x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysP j u : ℝ)) ∈ Pflat := by
        rw [mem_recessionCone_iff] at hjP
        exact hjP hx₀Pflat t (by positivity)
      have hInt_translate :
          (fun i : Fin n ↦
            (x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysP j u : ℝ))) (Fin.castAdd p i)) ∈
              integerVectors n := by
        simpa [Pi.add_apply, Pi.smul_apply, mul_comm, add_comm, add_left_comm, add_assoc] using
          integerVectors_add_nat_smul_of_integral
            hx₀Int
            (fun i : Fin n ↦ raysP j (Fin.castAdd p i))
            t
      have hS_translate :
          x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysP j u : ℝ)) ∈ Sflat := by
        exact
          (mem_flattened_mixed_integer_points_iff
            (P := P)
            (u := x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysP j u : ℝ)))).2
            ⟨hP_translate, hInt_translate⟩
      have hx : x₀ + (t : ℝ) • (fun u : Fin (n + p) ↦ (raysP j u : ℝ)) ∈ convexHull ℝ Sflat :=
        subset_convexHull ℝ Sflat hS_translate
      rw [hHull_eq] at hx
      exact hx
    have hrec_poly :
        (fun u : Fin (n + p) ↦ (raysP j u : ℝ)) ∈
          recessionCone ℝ (primal_feasible_region (AH.map (Rat.castHom ℝ)) (fun i ↦ (bH i : ℝ))) := by
      exact
        mem_recessionCone_of_natTranslateMem
          (AH.map (Rat.castHom ℝ))
          (fun i ↦ (bH i : ℝ))
          hx₀_hull_poly
          htranslate
    rw [hHull_eq_poly]
    exact hrec_poly
  have hPflat_subset_hull :
      recessionCone ℝ Pflat ⊆ recessionCone ℝ (convexHull ℝ Sflat) := by
    rw [hP_rec]
    change PointedCone.hull ℝ (Set.range (fun j ↦ fun u ↦ (raysP j u : ℝ))) ≤ recessionPointedCone ℝ (convexHull ℝ Sflat)
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hraysP_mem_hull j
  have hflat :
      recessionCone ℝ (convexHull ℝ Sflat) = recessionCone ℝ Pflat :=
    Set.Subset.antisymm hHull_subset_Pflat hPflat_subset_hull
  ext d
  constructor
  · intro hd
    have hdFlat :
        Fin.appendEquiv n p d ∈
          recessionCone ℝ ((Fin.appendEquiv n p) '' convexHull ℝ (mixed_integer_points P)) := by
      exact
        (mem_recessionCone_flatten_iff
          (Q := convexHull ℝ (mixed_integer_points P))
          (d := d)).2 hd
    rw [appendEquiv_image_convexHull, hflat] at hdFlat
    exact (mem_recessionCone_flatten_iff (Q := P) (d := d)).1 hdFlat
  · intro hd
    have hdFlat :
        Fin.appendEquiv n p d ∈ recessionCone ℝ Pflat := by
      exact (mem_recessionCone_flatten_iff (Q := P) (d := d)).2 hd
    have hdFlat' :
        Fin.appendEquiv n p d ∈
          recessionCone ℝ ((Fin.appendEquiv n p) '' convexHull ℝ (mixed_integer_points P)) := by
      rw [appendEquiv_image_convexHull, hflat]
      exact hdFlat
    exact
      (mem_recessionCone_flatten_iff
        (Q := convexHull ℝ (mixed_integer_points P))
        (d := d)).1 hdFlat'

variable {m : ℕ}

/-- Integer coordinate vectors form the integer span of the standard coordinate basis. -/
private lemma integerVectors_eq_zspan_piBasis (k : ℕ) :
    integerVectors k =
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k))) : Set (Fin k → ℝ)) := by
  ext x
  rw [mem_integerVectors_iff]
  constructor
  · rintro ⟨z, rfl⟩
    -- The integer coordinates are exactly the coordinates of the vector on the standard basis.
    change (Int.cast ∘ z : Fin k → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k)))
    rw [(Pi.basisFun ℝ (Fin k)).mem_span_iff_repr_mem ℤ]
    intro i
    exact ⟨z i, by simp [Pi.basisFun_repr]⟩
  · intro hx
    -- Integral coordinates on the standard basis reconstruct the real integer vector.
    change x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k))) at hx
    rw [(Pi.basisFun ℝ (Fin k)).mem_span_iff_repr_mem ℤ] at hx
    choose z hz using hx
    refine ⟨z, ?_⟩
    ext i
    simpa [Pi.basisFun_repr] using (hz i).symm

/-- The rows inherited from the original matrix are unchanged after
adjoining the fixed-leading-block inequalities. -/
private lemma fixedFirstBlockRows_mulVec_original
    {n p m : ℕ}
    (M : Matrix (Fin m) (Fin (n + p)) ℝ)
    (u : Fin (n + p) → ℝ)
    (i : Fin m) :
    (Fin.append M
        (Fin.append
          (fun i : Fin n ↦ fun j : Fin (n + p) ↦
            if j = Fin.castAdd p i then 1 else 0)
          (fun i : Fin n ↦ fun j : Fin (n + p) ↦
            if j = Fin.castAdd p i then -1 else 0)) *ᵥ u)
        (Fin.castAdd (n + n) i) =
      (M *ᵥ u) i := by
  exact congrArg (fun row : Fin (n + p) → ℝ ↦ row ⬝ᵥ u)
    (Fin.append_left (fun (r : Fin m) (j : Fin (n + p)) ↦ M r j)
      (Fin.append
        (fun (r : Fin n) j ↦ if j = Fin.castAdd p r then (1 : ℝ) else 0)
        (fun (r : Fin n) j ↦ if j = Fin.castAdd p r then (-1 : ℝ) else 0)) i)

/-- Adjoining a fixed leading block adds the upper coordinate rows for
that block. -/
private lemma fixedFirstBlockRows_mulVec_upper
    {n p m : ℕ}
    (M : Matrix (Fin m) (Fin (n + p)) ℝ)
    (u : Fin (n + p) → ℝ)
    (i : Fin n) :
    (Fin.append M
        (Fin.append
          (fun i : Fin n ↦ fun j : Fin (n + p) ↦
            if j = Fin.castAdd p i then 1 else 0)
          (fun i : Fin n ↦ fun j : Fin (n + p) ↦
            if j = Fin.castAdd p i then -1 else 0)) *ᵥ u)
        (Fin.natAdd m (Fin.castAdd n i)) =
      u (Fin.castAdd p i) := by
  let upper (r : Fin n) (j : Fin (n + p)) : ℝ := if j = Fin.castAdd p r then 1 else 0
  let lower (r : Fin n) (j : Fin (n + p)) : ℝ := if j = Fin.castAdd p r then -1 else 0
  have hrow :
      Fin.append (fun (r : Fin m) (j : Fin (n + p)) ↦ M r j) (Fin.append upper lower)
        (Fin.natAdd m (Fin.castAdd n i)) = upper i := by
    rw [Fin.append_right, Fin.append_left]
  calc
    _ = upper i ⬝ᵥ u := congrArg (fun row ↦ row ⬝ᵥ u) hrow
    _ = _ := by simp [upper, dotProduct, ite_mul]

/-- Adjoining a fixed leading block adds the lower coordinate rows for
that block. -/
private lemma fixedFirstBlockRows_mulVec_lower
    {n p m : ℕ}
    (M : Matrix (Fin m) (Fin (n + p)) ℝ)
    (u : Fin (n + p) → ℝ)
    (i : Fin n) :
    (Fin.append M
        (Fin.append
          (fun i : Fin n ↦ fun j : Fin (n + p) ↦
            if j = Fin.castAdd p i then 1 else 0)
          (fun i : Fin n ↦ fun j : Fin (n + p) ↦
            if j = Fin.castAdd p i then -1 else 0)) *ᵥ u)
        (Fin.natAdd m (Fin.natAdd n i)) =
      -u (Fin.castAdd p i) := by
  let upper (r : Fin n) (j : Fin (n + p)) : ℝ := if j = Fin.castAdd p r then 1 else 0
  let lower (r : Fin n) (j : Fin (n + p)) : ℝ := if j = Fin.castAdd p r then -1 else 0
  have hrow :
      Fin.append (fun (r : Fin m) (j : Fin (n + p)) ↦ M r j) (Fin.append upper lower)
        (Fin.natAdd m (Fin.natAdd n i)) = lower i := by
    rw [Fin.append_right, Fin.append_right]
  calc
    _ = lower i ⬝ᵥ u := congrArg (fun row ↦ row ⬝ᵥ u) hrow
    _ = _ := by simp [lower, dotProduct, ite_mul]

/-- The right-hand sides inherited from the original system are unchanged
after adjoining the fixed-leading-block inequalities. -/
private lemma fixedFirstBlockRhs_original
    {n m : ℕ}
    (b : Fin m → ℝ)
    (z : Fin n → ℝ)
    (i : Fin m) :
    Fin.append b (Fin.append z (fun i ↦ -z i)) (Fin.castAdd (n + n) i) = b i := by
  simp

/-- The upper right-hand side for a fixed leading coordinate is that
coordinate. -/
private lemma fixedFirstBlockRhs_upper
    {n m : ℕ}
    (b : Fin m → ℝ)
    (z : Fin n → ℝ)
    (i : Fin n) :
    Fin.append b (Fin.append z (fun i ↦ -z i))
        (Fin.natAdd m (Fin.castAdd n i)) = z i := by
  simp

/-- The lower right-hand side for a fixed leading coordinate is its
negation. -/
private lemma fixedFirstBlockRhs_lower
    {n m : ℕ}
    (b : Fin m → ℝ)
    (z : Fin n → ℝ)
    (i : Fin n) :
    Fin.append b (Fin.append z (fun i ↦ -z i))
        (Fin.natAdd m (Fin.natAdd n i)) = -z i := by
  rw [Fin.append_right, Fin.append_right]

/-- Fixing the leading `n` coordinates of a matrix polyhedron gives a
matrix polyhedron. -/
private lemma isPolyhedron_fixedFirstBlock
    {n p : ℕ} {P : Set (Fin (n + p) → ℝ)}
    (hP : is_polyhedron P)
    (z : Fin n → ℝ) :
    is_polyhedron
      (P ∩ {u : Fin (n + p) → ℝ | ∀ i : Fin n, u (Fin.castAdd p i) = z i}) := by
  rcases hP with ⟨m, M, b, rfl⟩
  let A : Matrix (Fin (m + (n + n))) (Fin (n + p)) ℝ :=
    Fin.append M
        (Fin.append
          (fun i j ↦ if j = Fin.castAdd p i then 1 else 0)
          (fun i j ↦ if j = Fin.castAdd p i then -1 else 0))
  let c : Fin (m + (n + n)) → ℝ :=
    Fin.append b
      (Fin.append (fun i ↦ z i) (fun i ↦ -z i))
  refine ⟨m + (n + n), A, c, ?_⟩
  ext u
  rw [Set.mem_inter_iff, mem_primal_feasible_region_iff, mem_primal_feasible_region_iff]
  constructor
  · rintro ⟨huP, huFix⟩ r
    refine Fin.addCases ?_ ?_ r
    · intro i
      rw [fixedFirstBlockRows_mulVec_original]
      simpa [c, fixedFirstBlockRhs_original, primal_feasible_region] using huP i
    · intro r'
      refine Fin.addCases ?_ ?_ r'
      · intro i
        have hi : u (Fin.castAdd p i) = z i := huFix i
        rw [fixedFirstBlockRows_mulVec_upper, hi]
        have hc : c (Fin.natAdd m (Fin.castAdd n i)) = z i := by
          simpa [c] using fixedFirstBlockRhs_upper (n := n) (m := m) b z i
        rw [hc]
      · intro i
        have hi : u (Fin.castAdd p i) = z i := huFix i
        rw [fixedFirstBlockRows_mulVec_lower, hi]
        have hc : c (Fin.natAdd m (Fin.natAdd n i)) = -z i := by
          simpa [c] using fixedFirstBlockRhs_lower (n := n) (m := m) b z i
        rw [hc]
  · intro hu
    constructor
    · intro i
      have hi := hu (Fin.castAdd (n + n) i)
      rw [fixedFirstBlockRows_mulVec_original] at hi
      simpa [c, fixedFirstBlockRhs_original, primal_feasible_region] using hi
    · intro i
      have hUpper := hu (Fin.natAdd m (Fin.castAdd n i))
      have hLower := hu (Fin.natAdd m (Fin.natAdd n i))
      have hUpper' : u (Fin.castAdd p i) ≤ z i := by
        rw [fixedFirstBlockRows_mulVec_upper] at hUpper
        have hc : c (Fin.natAdd m (Fin.castAdd n i)) = z i := by
          simpa [c] using fixedFirstBlockRhs_upper (n := n) (m := m) b z i
        rw [hc] at hUpper
        exact hUpper
      have hLower' : -u (Fin.castAdd p i) ≤ -z i := by
        rw [fixedFirstBlockRows_mulVec_lower] at hLower
        have hc : c (Fin.natAdd m (Fin.natAdd n i)) = -z i := by
          simpa [c] using fixedFirstBlockRhs_lower (n := n) (m := m) b z i
        rw [hc] at hLower
        exact hLower
      exact le_antisymm hUpper' (neg_le_neg_iff.mp hLower')

/-- The closed unit box is the convex hull of its finitely many zero-one
vertices. -/
private lemma unitBox_eq_convexHull_zeroOneCube (d : ℕ) :
    Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
      convexHull ℝ (ReasLib.Optimization.IntegerProgramming.zero_one_cube d) := by
  rw [ReasLib.Optimization.IntegerProgramming.zero_one_cube, convexHull_pi]
  simp only [convexHull_pair, segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)]

/-- The fractional ray box is a polytope. -/
private lemma fractionalRayBox_isPolytope
    {d q : ℕ}
    (rays : Fin q → Fin d → ℤ) :
    (integral_intcone.fractionalRayBox rays).IsPolytope ℝ := by
  let cubeVertex : (Fin q → Bool) → Fin q → ℝ :=
    fun b j ↦ if b j then 1 else 0
  have hCubeRange : ReasLib.Optimization.IntegerProgramming.zero_one_cube q = Set.range cubeVertex := by
    ext x
    rw [ReasLib.Optimization.IntegerProgramming.mem_zero_one_cube_iff]
    constructor
    · intro hx
      let b : Fin q → Bool := fun j ↦ x j = 1
      refine ⟨b, ?_⟩
      ext j
      by_cases hbj : b j
      · have hxj : x j = 1 := by simpa [b] using hbj
        simp [cubeVertex, hbj, hxj]
      · have hxj : x j = 0 := by
          rcases hx j with hzero | hone
          · exact hzero
          · exact False.elim (hbj (by simp [b, hone]))
        simp [cubeVertex, hbj, hxj]
    · rintro ⟨b, rfl⟩ j
      by_cases hbj : b j
      · right
        simp [cubeVertex, hbj]
      · left
        simp [cubeVertex, hbj]
  let L : (Fin q → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun μ ↦ ∑ j : Fin q, μ j • (fun i : Fin d ↦ (rays j i : ℝ))
      map_add' := by
        intro μ ν
        ext i
        simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a μ
        ext i
        simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  let vertex : (Fin q → Bool) → Fin d → ℝ := fun b i ↦
    ∑ j : Fin q, cubeVertex b j * (rays j i : ℝ)
  have hL_apply (μ : Fin q → ℝ) :
      L μ = ∑ j : Fin q, μ j • (fun i : Fin d ↦ (rays j i : ℝ)) := by
    dsimp [L]
  have hRange : L '' Set.range cubeVertex = Set.range vertex := by
    ext x
    constructor
    · rintro ⟨μ, ⟨b, rfl⟩, rfl⟩
      refine ⟨b, ?_⟩
      rw [hL_apply]
      ext i
      simp [vertex, Pi.smul_apply, smul_eq_mul]
    · rintro ⟨b, rfl⟩
      refine ⟨cubeVertex b, ⟨b, rfl⟩, ?_⟩
      rw [hL_apply]
      ext i
      simp [vertex, Pi.smul_apply, smul_eq_mul]
  refine ⟨Set.range vertex, Set.finite_range vertex, ?_⟩
  calc
    integral_intcone.fractionalRayBox rays
        = L '' Set.univ.pi (fun _ : Fin q ↦ Set.Icc (0 : ℝ) 1) := rfl
    _ = L '' convexHull ℝ (ReasLib.Optimization.IntegerProgramming.zero_one_cube q) := by
          rw [unitBox_eq_convexHull_zeroOneCube]
    _ = L '' convexHull ℝ (Set.range cubeVertex) := by
          rw [hCubeRange]
    _ = convexHull ℝ (L '' Set.range cubeVertex) := by
          rw [L.image_convexHull]
    _ = convexHull ℝ (Set.range vertex) := by
          rw [hRange]

/-- The integer slice of a bounded polytope has a polytope convex hull.
The projection to the first block is bounded, so it meets the integer lattice in only finitely many
points; each resulting fixed-coordinate fiber is a bounded polyhedron. -/
private lemma isPolytope_convexHull_firstBlockIntegerSlice
    {n p : ℕ}
    {R : Set (Fin (n + p) → ℝ)}
    (hR : R.IsPolytope ℝ) :
    (convexHull ℝ (R ∩ firstBlockIntegerSet n p)).IsPolytope ℝ := by
  classical
  let project : (Fin (n + p) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin n ↦
      ContinuousLinearMap.proj (Fin.castAdd p i)
  have hRbounded : Bornology.IsBounded R := hR.isBounded
  have hRpolyhedron : is_polyhedron R := ((polytope_iff_bounded_polyhedron R).1 hR).1
  have hfiniteFirstBlocks :
      Set.Finite
        ((project '' R) ∩
          (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) :
            Set (Fin n → ℝ))) := by
    exact
      ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin n))
        (hRbounded.image project)
  have hfiniteIntegerFirstBlocks :
      Set.Finite ((project '' R) ∩ integerVectors n) := by
    rw [integerVectors_eq_zspan_piBasis n]
    exact hfiniteFirstBlocks
  obtain ⟨k, z, -, hz_range⟩ := hfiniteIntegerFirstBlocks.fin_param
  let fibers : Fin k → Set (Fin (n + p) → ℝ) := fun j ↦
    R ∩ {u | ∀ i : Fin n, u (Fin.castAdd p i) = z j i}
  have hslice_eq :
      (R ∩ firstBlockIntegerSet n p) = ⋃ j : Fin k, fibers j := by
    ext u
    constructor
    · intro hu
      have huInt :
          (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n := by
        simpa [firstBlockIntegerSet] using hu.2
      have huProjected :
          project u ∈ (project '' R) ∩ integerVectors n :=
        ⟨⟨u, hu.1, rfl⟩, huInt⟩
      rw [← hz_range] at huProjected
      rcases huProjected with ⟨j, hj⟩
      refine Set.mem_iUnion.2 ⟨j, hu.1, ?_⟩
      intro i
      simpa [project] using (congrFun hj i).symm
    · intro hu
      rcases Set.mem_iUnion.1 hu with ⟨j, huj⟩
      refine ⟨huj.1, ?_⟩
      have hzj :
          z j ∈ (project '' R) ∩ integerVectors n := by
        rw [← hz_range]
        exact ⟨j, rfl⟩
      rw [firstBlockIntegerSet]
      have hprojection : (fun i : Fin n ↦ u (Fin.castAdd p i)) = z j := by
        funext i
        exact huj.2 i
      change (fun i : Fin n ↦ u (Fin.castAdd p i)) ∈ integerVectors n
      rw [hprojection]
      exact hzj.2
  have hfibers : ∀ j : Fin k, (fibers j).IsPolytope ℝ := by
    intro j
    have hfiberPolyhedron : is_polyhedron (fibers j) := by
      simpa [fibers] using isPolyhedron_fixedFirstBlock hRpolyhedron (z j)
    have hfiberBounded : Bornology.IsBounded (fibers j) := by
      exact hRbounded.subset fun _ hu ↦ hu.1
    exact (polytope_iff_bounded_polyhedron (fibers j)).2 ⟨hfiberPolyhedron, hfiberBounded⟩
  have hHull : (convexHull ℝ (⋃ j : Fin k, fibers j)).IsPolytope ℝ :=
    Set.IsPolytope.convexHull_iUnion fibers hfibers
  simpa [hslice_eq] using hHull

/-- A nonempty polyhedron with rational constraint matrix and arbitrary real
right-hand side is a nonempty polytope translated by an integral cone. -/
private lemma flattenedRealRhsPolyhedron_eq_polytope_add_integralCone
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℝ)
    (h_nonempty :
      Set.Nonempty (rationalMatrixMixedPolyhedron A G b)) :
    ∃ Q : Set (Fin (n + p) → ℝ),
      Q.IsPolytope ℝ ∧
        Q.Nonempty ∧
          ∃ q : ℕ,
            ∃ rays : Fin q → Fin (n + p) → ℤ,
              Fin.appendEquiv n p '' rationalMatrixMixedPolyhedron A G b =
                Q + Conic.finitelyGeneratedCone (R := ℝ)
                  (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ)) ∧
              recessionCone ℝ
                  (Fin.appendEquiv n p ''
                    rationalMatrixMixedPolyhedron A G b) =
                Conic.finitelyGeneratedCone (R := ℝ)
                  (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ)) := by
  let Pflat : Set (Fin (n + p) → ℝ) :=
    Fin.appendEquiv n p '' rationalMatrixMixedPolyhedron A G b
  let M : Matrix (Fin m) (Fin (n + p)) ℝ :=
    mixedConstraintMatrix (A.map (Rat.castHom ℝ)) (G.map (Rat.castHom ℝ))
  have hPflat_eq : Pflat = primal_feasible_region M b := by
    simpa [Pflat, M, rationalMatrixMixedPolyhedron] using
      image_real_mixed_polyhedron_eq_polyhedron_le_set
        (A.map (Rat.castHom ℝ)) (G.map (Rat.castHom ℝ)) b
  have hPflat_nonempty : Pflat.Nonempty := by
    rcases h_nonempty with ⟨xy, hxy⟩
    exact ⟨Fin.appendEquiv n p xy, ⟨xy, hxy, rfl⟩⟩
  have hnonemptyMatrix : Set.Nonempty (primal_feasible_region M b) := by
    rw [← hPflat_eq]
    exact hPflat_nonempty
  have hpolyhedron : is_polyhedron Pflat := ⟨m, M, b, hPflat_eq⟩
  rcases (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).1 hpolyhedron with
    ⟨Q, hQ, q, realRays, hdecomp⟩
  rcases Set.IsPolytope.exists_fin_convexHull _ hQ with
    ⟨p', vertices, hQ_vertices⟩
  have hdecompPolyhedron :
      primal_feasible_region M b =
        convexHull ℝ (Set.range vertices) + Conic.finitelyGeneratedCone (R := ℝ) realRays := by
    calc
      primal_feasible_region M b = Pflat := hPflat_eq.symm
      _ = Q + Conic.finitelyGeneratedCone (R := ℝ) realRays := hdecomp
      _ = convexHull ℝ (Set.range vertices) + Conic.finitelyGeneratedCone (R := ℝ) realRays := by
            rw [hQ_vertices]
  have hrecessionReal :
      recessionCone ℝ Pflat = Conic.finitelyGeneratedCone (R := ℝ) realRays := by
    calc
      recessionCone ℝ Pflat = recessionCone ℝ (primal_feasible_region M b) := by rw [hPflat_eq]
      _ = Conic.finitelyGeneratedCone (R := ℝ) realRays :=
        polyhedron_recessionCone_eq_finitely_generated_cone
          M b vertices realRays hnonemptyMatrix hdecompPolyhedron
  have hnonemptyRationalMatrix :
      Set.Nonempty
        (primal_feasible_region
          ((mixedConstraintMatrix A G).map (Rat.castHom ℝ)) b) := by
    rw [mixedConstraintMatrix_map]
    rw [← hPflat_eq]
    exact hPflat_nonempty
  rcases primal_feasible_region.exists_integral_recession_generators
      (mixedConstraintMatrix A G) b hnonemptyRationalMatrix with
    ⟨qInt, integralRays, hrecessionIntegralMatrix⟩
  have hrecessionIntegral :
      recessionCone ℝ Pflat =
        Conic.finitelyGeneratedCone (R := ℝ)
          (fun j : Fin qInt ↦ fun i : Fin (n + p) ↦ (integralRays j i : ℝ)) := by
    calc
      recessionCone ℝ Pflat =
          recessionCone ℝ
            (primal_feasible_region
              ((mixedConstraintMatrix A G).map (Rat.castHom ℝ)) b) := by
            rw [hPflat_eq, mixedConstraintMatrix_map]
      _ = Conic.finitelyGeneratedCone (R := ℝ)
            (fun j : Fin qInt ↦ fun i : Fin (n + p) ↦ (integralRays j i : ℝ)) :=
            hrecessionIntegralMatrix
  have hcone_eq :
      Conic.finitelyGeneratedCone (R := ℝ) realRays =
        Conic.finitelyGeneratedCone (R := ℝ)
          (fun j : Fin qInt ↦ fun i : Fin (n + p) ↦ (integralRays j i : ℝ)) :=
    hrecessionReal.symm.trans hrecessionIntegral
  have hQ_nonempty : Q.Nonempty := by
    rcases hPflat_nonempty with ⟨u, hu⟩
    rw [hdecomp] at hu
    rcases Set.mem_add.1 hu with ⟨q, hq, c, -, -⟩
    exact ⟨q, hq⟩
  refine ⟨Q, hQ, hQ_nonempty, qInt, integralRays, ?_, hrecessionIntegral⟩
  calc
    Pflat = Q + Conic.finitelyGeneratedCone (R := ℝ) realRays := hdecomp
    _ = Q + Conic.finitelyGeneratedCone (R := ℝ)
          (fun j : Fin qInt ↦ fun i : Fin (n + p) ↦ (integralRays j i : ℝ)) := by
          rw [hcone_eq]

/-- The mixed-integer hull of a feasible region with rational constraint matrices
and an arbitrary real right-hand side is a mixed polyhedron. -/
theorem rationalMatrixMixedPolyhedron.hull_isPolyhedron
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℝ) :
    is_mixed_polyhedron
      (convexHull ℝ
        (mixed_integer_points (rationalMatrixMixedPolyhedron A G b))) := by
  let P := rationalMatrixMixedPolyhedron A G b
  let S := mixed_integer_points P
  let Sflat : Set (Fin (n + p) → ℝ) := Fin.appendEquiv n p '' S
  change is_polyhedron (Fin.appendEquiv n p '' convexHull ℝ S)
  rw [appendEquiv_image_convexHull]
  change is_polyhedron (convexHull ℝ Sflat)
  by_cases hS_nonempty : S.Nonempty
  · -- A feasible mixed point makes the ambient polyhedron nonempty, so it has a
    -- polytope-plus-integral-cone decomposition.
    have hP_nonempty : P.Nonempty :=
      nonempty_of_mixed_integer_points_nonempty (P := P) hS_nonempty
    rcases flattenedRealRhsPolyhedron_eq_polytope_add_integralCone A G b hP_nonempty with
      ⟨Q, hQ, -, q, rays, hdecomp, -⟩
    let Qbase : Set (Fin (n + p) → ℝ) := Q + integral_intcone.fractionalRayBox rays
    have hQbase : Qbase.IsPolytope ℝ := by
      dsimp [Qbase]
      exact hQ.add (fractionalRayBox_isPolytope rays)
    have hdecompIntegral : Fin.appendEquiv n p '' P = Qbase + integral_intcone rays := by
      calc
        Fin.appendEquiv n p '' P
            = Q + Conic.finitelyGeneratedCone (R := ℝ)
                (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ)) := hdecomp
        _ = Q + (integral_intcone.fractionalRayBox rays + integral_intcone rays) := by
              rw [integral_intcone.realCone_eq_fractionalRayBox_add]
        _ = Qbase + integral_intcone rays := by
              simp [Qbase, add_assoc]
    have hSdecomp :
        Sflat = (Qbase ∩ firstBlockIntegerSet n p) + integral_intcone rays := by
      simpa [Sflat, S] using
        flattenedMixedIntegerPoints_eq_baseSlice_add_integralIntcone
          (P := P) hdecompIntegral
    have hslice : (convexHull ℝ (Qbase ∩ firstBlockIntegerSet n p)).IsPolytope ℝ :=
      isPolytope_convexHull_firstBlockIntegerSlice hQbase
    -- Convexification distributes over the bounded slice and the integral cone.
    rw [hSdecomp, convexHull_add,
      integral_intcone.convexHull_eq_finitelyGeneratedCone]
    exact (is_polyhedron_iff_eq_polytope_add_finitely_generated_cone).2
      ⟨convexHull ℝ (Qbase ∩ firstBlockIntegerSet n p),
        hslice, q, (fun j i ↦ (rays j i : ℝ)), rfl⟩
  · -- The empty mixed-integer set has the explicit rational empty-polyhedron witness.
    have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS_nonempty
    have hSflat_empty : Sflat = ∅ := by
      simp [Sflat, hS_empty]
    rw [hSflat_empty, convexHull_empty]
    exact is_polyhedron_of_is_rational_polyhedron
      (is_rational_polyhedron_empty (k := n + p))

/-- If a region with rational constraint matrices and a real right-hand side has a
mixed-integer point, its mixed-integer hull has the same recession cone as the region. -/
theorem rationalMatrixMixedPolyhedron.hull_recessionCone_eq
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℝ)
    (hS_nonempty :
      Set.Nonempty (mixed_integer_points (rationalMatrixMixedPolyhedron A G b))) :
    recessionCone ℝ
        (convexHull ℝ (mixed_integer_points (rationalMatrixMixedPolyhedron A G b))) =
      recessionCone ℝ (rationalMatrixMixedPolyhedron A G b) := by
  let P := rationalMatrixMixedPolyhedron A G b
  let S := mixed_integer_points P
  let Pflat : Set (Fin (n + p) → ℝ) := Fin.appendEquiv n p '' P
  let Sflat : Set (Fin (n + p) → ℝ) := Fin.appendEquiv n p '' S
  have hP_nonempty : P.Nonempty :=
    nonempty_of_mixed_integer_points_nonempty (P := P) hS_nonempty
  rcases flattenedRealRhsPolyhedron_eq_polytope_add_integralCone A G b hP_nonempty with
    ⟨Q, hQ, -, q, rays, hdecomp, hrecession⟩
  let Qbase : Set (Fin (n + p) → ℝ) := Q + integral_intcone.fractionalRayBox rays
  have hQbase : Qbase.IsPolytope ℝ := by
    dsimp [Qbase]
    exact hQ.add (fractionalRayBox_isPolytope rays)
  have hdecompIntegral : Pflat = Qbase + integral_intcone rays := by
    calc
      Pflat = Q + Conic.finitelyGeneratedCone (R := ℝ)
          (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ)) := hdecomp
      _ = Q + (integral_intcone.fractionalRayBox rays + integral_intcone rays) := by
            rw [integral_intcone.realCone_eq_fractionalRayBox_add]
      _ = Qbase + integral_intcone rays := by
            simp [Qbase, add_assoc]
  have hSdecomp :
      Sflat = (Qbase ∩ firstBlockIntegerSet n p) + integral_intcone rays := by
    simpa [Sflat, S, Pflat] using
      flattenedMixedIntegerPoints_eq_baseSlice_add_integralIntcone
        (P := P) hdecompIntegral
  have hslice : (convexHull ℝ (Qbase ∩ firstBlockIntegerSet n p)).IsPolytope ℝ :=
    isPolytope_convexHull_firstBlockIntegerSlice hQbase
  have hslice_nonempty : (Qbase ∩ firstBlockIntegerSet n p).Nonempty := by
    -- A mixed-integer point in the flattened set projects to its bounded base part.
    rcases hS_nonempty with ⟨xy, hxy⟩
    have huS : Fin.appendEquiv n p xy ∈ Sflat := ⟨xy, hxy, rfl⟩
    rw [hSdecomp] at huS
    rcases Set.mem_add.1 huS with ⟨u, hu, c, hc, hsum⟩
    exact ⟨u, hu⟩
  have hsliceHull_nonempty :
      (convexHull ℝ (Qbase ∩ firstBlockIntegerSet n p)).Nonempty := by
    rcases hslice_nonempty with ⟨u, hu⟩
    exact ⟨u, subset_convexHull ℝ _ hu⟩
  have hHullDecomp :
      convexHull ℝ Sflat =
        convexHull ℝ (Qbase ∩ firstBlockIntegerSet n p) +
          Conic.finitelyGeneratedCone (R := ℝ)
            (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ)) := by
    calc
      convexHull ℝ Sflat
          = convexHull ℝ
              ((Qbase ∩ firstBlockIntegerSet n p) + integral_intcone rays) := by
              rw [hSdecomp]
      _ = convexHull ℝ (Qbase ∩ firstBlockIntegerSet n p) +
            convexHull ℝ (integral_intcone rays) := by
              rw [convexHull_add]
      _ = convexHull ℝ (Qbase ∩ firstBlockIntegerSet n p) +
            Conic.finitelyGeneratedCone (R := ℝ)
              (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ)) := by
              rw [integral_intcone.convexHull_eq_finitelyGeneratedCone]
  have hHullRec :
      recessionCone ℝ (convexHull ℝ Sflat) =
        Conic.finitelyGeneratedCone (R := ℝ)
          (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ)) := by
    calc
      recessionCone ℝ (convexHull ℝ Sflat)
          = recessionCone ℝ
              (convexHull ℝ (Qbase ∩ firstBlockIntegerSet n p) +
                Conic.finitelyGeneratedCone (R := ℝ)
                  (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ))) := by
              rw [hHullDecomp]
      _ = Conic.finitelyGeneratedCone (R := ℝ)
            (fun j : Fin q ↦ fun i : Fin (n + p) ↦ (rays j i : ℝ)) := by
              let r : Fin q → Fin (n + p) → ℝ := fun j i ↦ (rays j i : ℝ)
              have hclosed :
                  IsClosed (↑(PointedCone.hull ℝ (Set.range r)) : Set (Fin (n + p) → ℝ)) := by
                rw [Matrix.coe_columnCone_eq_hull_range r]
                exact Matrix.isClosed_columnCone r
              exact recessionCone_add_eq_of_isBounded_of_isClosed
                _ (PointedCone.hull ℝ (Set.range r)) hslice.isBounded hsliceHull_nonempty hclosed
  have hflat : recessionCone ℝ (convexHull ℝ Sflat) = recessionCone ℝ Pflat :=
    hHullRec.trans hrecession.symm
  -- Flattening is an equivalence, so the equality descends to the original mixed spaces.
  ext d
  constructor
  · intro hd
    have hdFlat :
        Fin.appendEquiv n p d ∈
          recessionCone ℝ (Fin.appendEquiv n p '' convexHull ℝ S) :=
      (mem_recessionCone_flatten_iff
        (Q := convexHull ℝ S) (d := d)).2 hd
    rw [appendEquiv_image_convexHull, hflat] at hdFlat
    exact (mem_recessionCone_flatten_iff (Q := P) (d := d)).1 hdFlat
  · intro hd
    have hdFlat : Fin.appendEquiv n p d ∈ recessionCone ℝ Pflat :=
      (mem_recessionCone_flatten_iff (Q := P) (d := d)).2 hd
    have hdFlat' :
        Fin.appendEquiv n p d ∈
          recessionCone ℝ (Fin.appendEquiv n p '' convexHull ℝ S) := by
      rw [appendEquiv_image_convexHull, hflat]
      exact hdFlat
    exact (mem_recessionCone_flatten_iff (Q := convexHull ℝ S) (d := d)).1 hdFlat'
