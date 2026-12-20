/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Transporting projection cycles by linear isometries

Applying a linear isometry to the phase data transports the residuals, vertices,
and supporting normals. Preservation of inner products gives the same
support inequalities, including the strict ones. The convex hulls defining
the two projection sets become the images of the original hulls.

In a finite-dimensional target space, the common cyclic rotation on the
embedded data extends from the range of the embedding to an orthogonal
transformation of the ambient space.
-/

public section

namespace ConsensusADMM

/-- A linear isometry commutes with the residual family of cyclic multiplier data. -/
theorem ProjectionCycle.residual_comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (gamma : ℝ) (nu : ZMod N → E) (i : ZMod N) :
    ProjectionCycle.residual gamma (fun j ↦ e (nu j)) i =
      e (ProjectionCycle.residual gamma nu i) := by
  -- Move the isometry through the defining scalar multiple and difference.
  simp only [ProjectionCycle.residual_apply, LinearIsometry.map_smul,
    LinearIsometry.map_sub]

/-- A linear isometry commutes with the first vertex family of projection-cycle data. -/
theorem ProjectionCycle.xVertex_comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (gamma : ℝ) (eta nu : ZMod N → E) (i : ZMod N) :
    ProjectionCycle.xVertex gamma (fun j ↦ e (eta j)) (fun j ↦ e (nu j)) i =
      e (ProjectionCycle.xVertex gamma eta nu i) := by
  -- Transport the vertex sum after transporting its residual term.
  rw [ProjectionCycle.xVertex_apply, ProjectionCycle.xVertex_apply,
    ProjectionCycle.residual_comp_linearIsometry, LinearIsometry.map_add]

/-- A linear isometry commutes with the first supporting-normal family. -/
theorem ProjectionCycle.firstNormal_comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (gamma : ℝ) (eta nu : ZMod N → E) (i : ZMod N) :
    ProjectionCycle.firstNormal gamma (fun j ↦ e (eta j)) (fun j ↦ e (nu j)) i =
      e (ProjectionCycle.firstNormal gamma eta nu i) := by
  -- Transport both differences after normalizing the mapped vertex.
  rw [ProjectionCycle.firstNormal_apply, ProjectionCycle.firstNormal_apply,
    ProjectionCycle.xVertex_comp_linearIsometry, LinearIsometry.map_sub,
    LinearIsometry.map_sub]

/-- A linear isometry commutes with the second supporting-normal family. -/
theorem ProjectionCycle.secondNormal_comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (gamma : ℝ) (nu : ZMod N → E) (i : ZMod N) :
    ProjectionCycle.secondNormal gamma (fun j ↦ e (nu j)) i =
      e (ProjectionCycle.secondNormal gamma nu i) := by
  -- Transport the normal sum after normalizing the mapped residual.
  rw [ProjectionCycle.secondNormal_apply, ProjectionCycle.secondNormal_apply,
    ProjectionCycle.residual_comp_linearIsometry, LinearIsometry.map_add]

/-- Linear isometries preserve projection cycles. -/
theorem IsProjectionCycle.comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (gamma : ℝ) (eta nu : ZMod N → E)
    (cycle : IsProjectionCycle gamma eta nu) :
    IsProjectionCycle gamma (fun i ↦ e (eta i)) (fun i ↦ e (nu i)) := by
  -- Rewrite every mapped support pairing to its source pairing.
  constructor
  · intro i
    refine ⟨?_, ?_⟩
    · rw [ProjectionCycle.firstNormal_comp_linearIsometry,
        ProjectionCycle.xVertex_comp_linearIsometry, LinearIsometry.inner_map_map]
      exact (cycle.1 i).1
    · intro j hj
      rw [ProjectionCycle.firstNormal_comp_linearIsometry,
        ProjectionCycle.xVertex_comp_linearIsometry,
        ProjectionCycle.xVertex_comp_linearIsometry, ← LinearIsometry.map_sub,
        LinearIsometry.inner_map_map]
      exact (cycle.1 i).2 j hj
  · intro i
    refine ⟨?_, ?_⟩
    · rw [ProjectionCycle.secondNormal_comp_linearIsometry,
        LinearIsometry.inner_map_map]
      exact (cycle.2 i).1
    · intro j hj
      rw [ProjectionCycle.secondNormal_comp_linearIsometry, ← LinearIsometry.map_sub,
        LinearIsometry.inner_map_map]
      exact (cycle.2 i).2 j hj

/-- Linear isometries preserve strict projection cycles. -/
theorem IsStrictProjectionCycle.comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (gamma : ℝ) (eta nu : ZMod N → E)
    (cycle : IsStrictProjectionCycle gamma eta nu) :
    IsStrictProjectionCycle gamma (fun i ↦ e (eta i)) (fun i ↦ e (nu i)) := by
  -- Strictness is expressed only through inner products of vertices, normals,
  -- and their differences, all of which are preserved by a linear isometry.
  constructor
  · intro i
    refine ⟨?_, ?_⟩
    · rw [ProjectionCycle.firstNormal_comp_linearIsometry,
        ProjectionCycle.xVertex_comp_linearIsometry, LinearIsometry.inner_map_map]
      exact (cycle.1 i).1
    · intro j hj
      rw [ProjectionCycle.firstNormal_comp_linearIsometry,
        ProjectionCycle.xVertex_comp_linearIsometry,
        ProjectionCycle.xVertex_comp_linearIsometry, ← LinearIsometry.map_sub,
        LinearIsometry.inner_map_map]
      exact (cycle.1 i).2 j hj
  · intro i
    refine ⟨?_, ?_⟩
    · rw [ProjectionCycle.secondNormal_comp_linearIsometry,
        LinearIsometry.inner_map_map]
      exact (cycle.2 i).1
    · intro j hj
      rw [ProjectionCycle.secondNormal_comp_linearIsometry, ← LinearIsometry.map_sub,
        LinearIsometry.inner_map_map]
      exact (cycle.2 i).2 j hj

/-- A linear isometry sends the first projection-cycle hull to the hull of the
transported cycle. -/
theorem ProjectionCycle.xSet_comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (gamma : ℝ) (eta nu : ZMod N → E) :
    ProjectionCycle.xSet gamma (fun i ↦ e (eta i)) (fun i ↦ e (nu i)) =
      e '' ProjectionCycle.xSet gamma eta nu := by
  -- Move the convex hull through the linear map and identify its generators.
  rw [ProjectionCycle.xSet_def, ProjectionCycle.xSet_def]
  rw [show (e : E → F) = e.toLinearMap from rfl, e.toLinearMap.image_convexHull]
  congr 1
  ext z
  constructor
  · intro hz
    rcases hz with hz | hz
    · refine ⟨0, Set.mem_insert 0 _, ?_⟩
      simp only [hz, map_zero]
    · obtain ⟨i, rfl⟩ := hz
      refine ⟨ProjectionCycle.xVertex gamma eta nu i, ?_, ?_⟩
      · exact Set.mem_insert_of_mem 0 ⟨i, rfl⟩
      · exact (ProjectionCycle.xVertex_comp_linearIsometry e gamma eta nu i).symm
  · rintro ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · left
      simp only [hz, map_zero]
    · obtain ⟨i, rfl⟩ := hz
      right
      exact ⟨i, ProjectionCycle.xVertex_comp_linearIsometry e gamma eta nu i⟩

/-- A linear isometry sends the second projection-cycle hull to the hull of the
transported cycle. -/
theorem ProjectionCycle.ySet_comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (eta : ZMod N → E) :
    ProjectionCycle.ySet (fun i ↦ e (eta i)) = e '' ProjectionCycle.ySet eta := by
  -- Move the convex hull through the linear map and identify its generators.
  rw [ProjectionCycle.ySet_def, ProjectionCycle.ySet_def]
  rw [show (e : E → F) = e.toLinearMap from rfl, e.toLinearMap.image_convexHull]
  congr 1
  ext z
  constructor
  · intro hz
    rcases hz with hz | hz
    · refine ⟨0, Set.mem_insert 0 _, ?_⟩
      simp only [hz, map_zero]
    · obtain ⟨i, rfl⟩ := hz
      exact ⟨eta i, Set.mem_insert_of_mem 0 ⟨i, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · left
      simp only [hz, map_zero]
    · obtain ⟨i, rfl⟩ := hz
      right
      exact ⟨i, rfl⟩

/-- An isometric embedding into a finite-dimensional real inner product space preserves
a common orthogonal rotation of the two phase families. -/
theorem ProjectionCycle.HasOrthogonalCyclicSymmetry.comp_linearIsometry
    {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E →ₗᵢ[ℝ] F) {eta nu : ZMod N → E}
    (symmetry : ProjectionCycle.HasOrthogonalCyclicSymmetry eta nu) :
    ProjectionCycle.HasOrthogonalCyclicSymmetry
      (fun i ↦ e (eta i)) (fun i ↦ e (nu i)) := by
  -- Conjugate the source symmetry to the range of the embedding.
  obtain ⟨U, hU⟩ := symmetry
  let rangeAction : LinearMap.range e.toLinearMap →ₗᵢ[ℝ] F :=
    e.comp (U.toLinearIsometry.comp e.equivRange.symm.toLinearIsometry)
  -- Extend this range isometry to the ambient space and upgrade it
  -- to an equivalence using finite-dimensional injective-surjective duality.
  let ambientAction : F →ₗᵢ[ℝ] F := rangeAction.extend
  have ambientAction_surjective : Function.Surjective ambientAction := by
    exact LinearMap.surjective_of_injective (f := ambientAction.toLinearMap)
      ambientAction.injective
  let ambientEquiv : F ≃ₗᵢ[ℝ] F :=
    LinearIsometryEquiv.ofSurjective ambientAction ambientAction_surjective
  refine ⟨ambientEquiv, ?_⟩
  intro i
  obtain ⟨heta, hnu⟩ := hU i
  constructor
  · -- On an included phase vector, the ambient extension agrees with the
    -- conjugated source symmetry.
    change ambientEquiv (e (eta i)) = e (eta (i + 1))
    rw [LinearIsometryEquiv.coe_ofSurjective]
    have range_apply := LinearIsometry.extend_apply rangeAction (e.equivRange (eta i))
    simpa only [ambientAction, rangeAction, LinearIsometry.coe_comp,
      Function.comp_apply, LinearIsometry.equivRange_apply_coe,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
      heta] using range_apply
  · -- The same extension identity advances the multiplier family.
    change ambientEquiv (e (nu i)) = e (nu (i + 1))
    rw [LinearIsometryEquiv.coe_ofSurjective]
    have range_apply := LinearIsometry.extend_apply rangeAction (e.equivRange (nu i))
    simpa only [ambientAction, rangeAction, LinearIsometry.coe_comp,
      Function.comp_apply, LinearIsometry.equivRange_apply_coe,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply,
      hnu] using range_apply

end ConsensusADMM
