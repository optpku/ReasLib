/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic Cramer vectors

For a matrix family with real analytic entries and a fixed right-hand side,
the Cramer vector is analytic even at singular matrices. Its coordinates are
determinants with one column replaced by the right-hand side.

Applied to the Jacobian of an analytic coordinate map, this construction
gives an analytic vector field that the Jacobian sends to the fixed direction
multiplied by its determinant.
-/

public section

open Set Filter
open scoped Topology

/-- For a fixed right-hand side, the Cramer vector of an entrywise analytic matrix family
is analytic on neighborhoods of the same set, including where the determinant vanishes. -/
lemma AnalyticOnNhd.cramer_of_entries {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {S : Set E} {M : E → Matrix ι ι ℝ} (rhs : ι → ℝ)
    (hM : ∀ i j, AnalyticOnNhd ℝ (fun z ↦ M z i j) S) :
    AnalyticOnNhd ℝ (fun z ↦ Matrix.cramer (M z) rhs) S := by
  intro z hz
  -- Each coordinate is the determinant of a matrix with one constant column.
  refine AnalyticAt.pi fun col ↦ ?_
  simp only [Matrix.cramer_apply, Matrix.det_apply', Matrix.updateCol_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
  by_cases hj : j = col
  · simpa only [ite_eq_left hj] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : E ↦ rhs (σ j)) z)
  · simpa only [ite_eq_right hj] using hM (σ j) j z hz

/-- For an analytic coordinate map on a finite real coordinate space, applying the
adjugate of its derivative matrix to a constant direction gives an analytic field.
The coordinate derivative sends this field to that direction scaled by its determinant. -/
lemma ReasLib.exists_analytic_cramer_field {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (ι → ℝ)} {coordinates : (ι → ℝ) → (ι → ℝ)}
    (rhs : ι → ℝ) (hCoords : AnalyticOnNhd ℝ coordinates S) :
    ∃ vertical, AnalyticOnNhd ℝ vertical S ∧
      ∀ z ∈ S, fderiv ℝ coordinates z (vertical z) =
        (LinearMap.toMatrix' (fderiv ℝ coordinates z).toLinearMap).det • rhs := by
  let M := fun z ↦ LinearMap.toMatrix' (fderiv ℝ coordinates z).toLinearMap
  refine ⟨fun z ↦ Matrix.cramer (M z) rhs, AnalyticOnNhd.cramer_of_entries rhs ?_, ?_⟩
  · -- Derivative matrix entries evaluate the analytic derivative at fixed basis vectors.
    intro i j z hz
    have hEvaluation : AnalyticAt ℝ (fun q ↦ fderiv ℝ coordinates q (Pi.single j 1)) z :=
      ((ContinuousLinearMap.id ℝ ((ι → ℝ) →L[ℝ] (ι → ℝ))).analyticAt_bilinear _).comp
        ((hCoords.fderiv z hz).prod analyticAt_const)
    exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).comp hEvaluation
  · -- Cramer's identity supplies the scaled direction without dividing by the determinant.
    intro z _
    simpa only [M, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe] using
      Matrix.mulVec_cramer (M z) rhs
