/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PolytopeFaces
import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetCount
import ReasLib.Analysis.Convex.MatrixPolyhedron.MinkowskiWeyl
import ReasLib.LinearAlgebra.FinAppend
public import ReasLib.Optimization.MixedInteger
import ReasLib.Optimization.LinearProgramming.RowRestriction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Face counts under polytope projection

Every nonempty exposed face of a first-coordinate projection lifts to a
distinct nonempty exposed face of the original polytope. A polytope
with m facets has at most 2ᵐ nonempty exposed faces, as seen by counting
the subsets of tight inequalities in an irredundant presentation.

Combining the bounds shows that the number of facets of a polytope
is at least the base-two logarithm of the number of nonempty exposed
faces of its projection.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

open Set

public section

/-- Concatenating two blocks of real coordinates preserves the number of nonempty exposed faces. -/
private lemma faceCount_appendEquiv_eq
    {n p : ℕ} (Q : Set (MixedRealPoint n p)) :
    faceCount Q = faceCount ((Fin.appendEquiv n p) '' Q) := by
  exact (faceCount_image_continuousLinearEquiv
    (Fin.appendLinearEquiv n p).toContinuousLinearEquiv Q).symm

/-- Concatenating two blocks of real coordinates preserves the number of facets. -/
private lemma facetCount_appendEquiv_eq
    {n p : ℕ}
    {Q : Set (MixedRealPoint n p)}
    :
    {F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard =
      {H : Set (Fin (n + p) → ℝ) |
        IsFacetOf (((Fin.appendEquiv n p) : MixedRealPoint n p → _) '' Q) H}.ncard := by
  exact (facetCount_image_continuousLinearEquiv
    (Fin.appendLinearEquiv n p).toContinuousLinearEquiv Q).symm

/-- An exposed face of the first-coordinate projection lifts to an exposed face of the original set. -/
private lemma lifted_exposed_face_of_projection
    {n p : ℕ}
    (P : Set (Fin n → ℝ))
    (Q : Set (MixedRealPoint n p))
    (hproj : P = Prod.fst '' Q)
    {F : Set (Fin n → ℝ)}
    (hF : IsExposed ℝ P F) :
    ∃ G : Set (MixedRealPoint n p), IsExposed ℝ Q G ∧ Prod.fst '' G = F := by
  subst P
  let f := ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin p → ℝ)
  exact ⟨Q ∩ Prod.fst ⁻¹' F, hF.preimage_inter_of_image f⟩

/-- A polytope has at least as many nonempty exposed faces as its first-coordinate projection. -/
theorem projection_face_count_le
    {n p : ℕ}
    (P : Set (Fin n → ℝ))
    (Q : Set (MixedRealPoint n p))
    (hP : P.IsPolytope ℝ)
    (hQ : Q.IsPolytope ℝ)
    (hproj : P = Prod.fst '' Q) :
    faceCount P ≤ faceCount Q := by
  subst P
  let f := ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin p → ℝ)
  let downstairs : Set (Set (Fin n → ℝ)) :=
    {F | IsExposed ℝ (f '' Q) F ∧ F.Nonempty}
  let upstairs : Set (Set (MixedRealPoint n p)) := {G | IsExposed ℝ Q G ∧ G.Nonempty}
  let liftFace : Set (Fin n → ℝ) → Set (MixedRealPoint n p) := fun F ↦ Q ∩ f ⁻¹' F
  have hfinite : upstairs.Finite :=
    (polytope_finite_exposed_faces hQ).subset (fun _ hF ↦ hF.1)
  have hmaps : Set.MapsTo liftFace downstairs upstairs := by
    intro F hF
    have hspec := (show IsExposed ℝ (f '' Q) F from hF.1).preimage_inter_of_image f
    refine ⟨hspec.1, ?_⟩
    obtain ⟨y, hy⟩ := (show F.Nonempty from hF.2)
    rw [← hspec.2] at hy
    obtain ⟨x, hx, _⟩ := hy
    exact ⟨x, hx⟩
  have hinj : Set.InjOn liftFace downstairs := by
    intro F hF G hG h
    have hf := ((show IsExposed ℝ (f '' Q) F from hF.1).preimage_inter_of_image f).2
    have hg := ((show IsExposed ℝ (f '' Q) G from hG.1).preimage_inter_of_image f).2
    exact hf.symm.trans ((congrArg (fun S : Set (MixedRealPoint n p) ↦ f '' S) h).trans hg)
  rw [faceCount_eq, faceCount_eq]
  exact Set.ncard_le_ncard_of_injOn liftFace hmaps hinj hfinite

/-- An upper bound of two to the power of the number of facets on the face count of a polytope
bounds the base-two logarithm of the projected face count by that number of facets. -/
private lemma log_face_count_le_facet_count_of_face_bound
    {n p : ℕ}
    (P : Set (Fin n → ℝ))
    (Q : Set (MixedRealPoint n p))
    (hQ : Q.IsPolytope ℝ)
    (hproj : P = Prod.fst '' Q)
    (hfaceBound : faceCount Q ≤
      2 ^ {F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard) :
    Real.logb 2 (faceCount P) ≤
      ({F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard : ℝ) := by
  classical
  rcases hQ with ⟨V, hV, hQ_eq⟩
  have hQ_poly : Q.IsPolytope ℝ := ⟨V, hV, hQ_eq⟩
  have hP : P.IsPolytope ℝ := by
    refine ⟨Prod.fst '' V, hV.image Prod.fst, ?_⟩
    -- The projection of a finite convex-hull presentation is again a finite convex hull.
    calc
      P = Prod.fst '' Q := hproj
      _ = Prod.fst '' convexHull ℝ V := by rw [hQ_eq]
      _ = convexHull ℝ (Prod.fst '' V) := by
        simpa using
          (LinearMap.image_convexHull (LinearMap.fst ℝ (Fin n → ℝ) (Fin p → ℝ)) V)
  have hcount_le :
      faceCount P ≤ 2 ^ {F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard := by
    exact le_trans (projection_face_count_le P Q hP hQ_poly hproj) hfaceBound
  by_cases hzero : faceCount P = 0
  · -- When the downstairs face count vanishes, `logb 2` collapses to `0`.
    have hnonneg : (0 : ℝ) ≤ ({F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard : ℝ) := by
      positivity
    have hlog_zero : Real.logb 2 (faceCount P) = 0 := by
      simp [hzero]
    rw [hlog_zero]
    exact hnonneg
  · have hpos_nat : 0 < faceCount P := Nat.pos_of_ne_zero hzero
    have hpos : (0 : ℝ) < faceCount P := by
      exact_mod_cast hpos_nat
    calc
      Real.logb 2 (faceCount P)
          ≤ Real.logb 2 (2 ^ {F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard) := by
            exact Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hcount_le)
      _ = Real.logb 2 ((2 : ℝ) ^ {F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard) := by
            norm_num
      _ = ({F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard : ℝ) * Real.logb 2 2 := by
            rw [Real.logb_pow]
      _ = ({F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard : ℝ) := by
            norm_num

/-- A real finite-coordinate polytope has at most two to the power of its number of facets
nonempty exposed faces. -/
lemma faceCount_le_two_pow_facets_fin
    {k : ℕ}
    {P : Set (Fin k → ℝ)}
    (hP : P.IsPolytope ℝ) :
    faceCount P ≤ 2 ^ {F : Set (Fin k → ℝ) | IsFacetOf P F}.ncard := by
  classical
  by_cases hP_empty : P = ∅
  · -- The empty polytope has no counted nonempty faces, so the bound is immediate.
    subst hP_empty
    have hcounted_empty :
        {F : Set (Fin k → ℝ) | IsExposed ℝ (∅ : Set (Fin k → ℝ)) F ∧ F.Nonempty} = ∅ := by
      ext F
      constructor
      · intro hF
        rcases hF with ⟨hF_exposed, hF_nonempty⟩
        rcases hF_nonempty with ⟨x, hxF⟩
        simpa using hF_exposed.subset hxF
      · simp
    simp [faceCount_eq, hcounted_empty]
  have hP_polyhedron : is_polyhedron P := (polytope_iff_bounded_polyhedron P).1 hP |>.1
  rcases is_polyhedron_iff.mp hP_polyhedron with ⟨m, A, b, hP_eq⟩
  have hP_nonempty : P.Nonempty := by
    exact Set.nonempty_iff_ne_empty.mpr hP_empty
  have hPoly_nonempty : (primal_feasible_region A b).Nonempty := by
    rw [hP_eq] at hP_nonempty
    exact hP_nonempty
  obtain ⟨m', A', b', hA', hminimal⟩ :=
    exists_irredundant_presentation_of_nonempty_polyhedron (A := A) (b := b) hPoly_nonempty
  have hP_eq' : P = primal_feasible_region A' b' := by
    calc
      P = primal_feasible_region A b := hP_eq
      _ = primal_feasible_region A' b' := hA'.symm
  -- First count nonempty exposed faces by active remaining rows in the irredundant presentation,
  -- then rewrite that row count as the facet count of `P`.
  calc
    faceCount P ≤ 2 ^ (remaining_inequality_indices A' b').ncard := by
      simpa [hP_eq'] using
        MatrixPolyhedron.faceCount_le_two_pow_remainingRows (A := A') (b := b') hP_eq'
    _ ≤ 2 ^ {F : Set (Fin k → ℝ) | IsFacetOf P F}.ncard := by
      exact Nat.pow_le_pow_right (by decide)
        (MatrixPolyhedron.remainingRows_ncard_le_facetCount
          (A := A') (b := b') hP_eq' hP_nonempty hminimal)

/-- A polytope in a product of two real coordinate spaces has at most two to the power of its
number of facets nonempty exposed faces. -/
lemma polytope_faces_le_two_pow_facets
    {n p : ℕ}
    {Q : Set (MixedRealPoint n p)} (hQ : Q.IsPolytope ℝ) :
    faceCount Q ≤ 2 ^ {F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard := by
  let eL :
      MixedRealPoint n p ≃ₗ[ℝ] (Fin (n + p) → ℝ) :=
    Fin.appendLinearEquiv n p
  let e :
      MixedRealPoint n p ≃L[ℝ] (Fin (n + p) → ℝ) :=
    eL.toContinuousLinearEquiv
  have hQflat : (e '' Q).IsPolytope ℝ := isPolytope_image_continuousLinearEquiv e hQ
  -- Transport the bound from the concatenated coordinate space.
  calc
    faceCount Q = faceCount ((Fin.appendEquiv n p) '' Q) := faceCount_appendEquiv_eq Q
    _ ≤ 2 ^ {F : Set (Fin (n + p) → ℝ) | IsFacetOf ((Fin.appendEquiv n p) '' Q) F}.ncard := by
          exact faceCount_le_two_pow_facets_fin hQflat
    _ = 2 ^ {F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard := by
          rw [← facetCount_appendEquiv_eq]

/-- The number of facets of a polytope bounds the base-two logarithm of the number of
nonempty exposed faces of its first-coordinate projection. -/
theorem log_face_count_le_facet_count
    {n p : ℕ}
    (P : Set (Fin n → ℝ))
    (Q : Set (MixedRealPoint n p))
    (hP : P.IsPolytope ℝ)
    (hQ : Q.IsPolytope ℝ)
    (hproj : P = Prod.fst '' Q) :
    Real.logb 2 (faceCount P) ≤
      ({F : Set (MixedRealPoint n p) | IsFacetOf Q F}.ncard : ℝ) := by
  exact log_face_count_le_facet_count_of_face_bound P Q hQ hproj
    (polytope_faces_le_two_pow_facets hQ)
