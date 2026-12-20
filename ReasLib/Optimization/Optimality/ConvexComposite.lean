/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ConvexComposite
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import ReasLib.Analysis.Calculus.ClarkeDifferential.ChainRule
import ReasLib.Analysis.Calculus.ContDiff.Lipschitz
import ReasLib.Analysis.Convex.Lipschitz
import ReasLib.Analysis.Convex.Subdifferential.Composition
import ReasLib.Analysis.InnerProductSpace.CoordinateLipschitz
import ReasLib.Analysis.InnerProductSpace.Congruence
import ReasLib.Optimization.Optimality.NonsmoothStationarity

/-!
# Stationarity of convex composite objectives

For a convex real-valued outer function composed with a continuously
differentiable inner map, a local minimizer admits an outer subgradient
whose Riesz representative is annihilated by the adjoint of the inner
derivative. The Euclidean result extends to finite-dimensional real
inner-product spaces by transporting the composition through
orthonormal coordinates.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

public section

noncomputable section

open scoped ClarkeDifferential

universe u v

namespace ReasLib
namespace ConvexComposite

variable {n m : ℕ}

/-- A continuous linear map pulls a functional back to zero exactly when its adjoint
annihilates the functional's Riesz representative. -/
private theorem comp_eq_zero_iff_adjoint_riesz_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (lam : StrongDual ℝ F) :
    lam.comp A = 0 ↔
      A.adjoint ((InnerProductSpace.toDual ℝ F).symm lam) = (0 : E) := by
  have hRiesz :
      (InnerProductSpace.toDual ℝ E)
        (A.adjoint ((InnerProductSpace.toDual ℝ F).symm lam)) = lam.comp A := by
    rw [A.toDual_adjoint, LinearIsometryEquiv.apply_symm_apply]
  rw [← hRiesz, ← (InnerProductSpace.toDual ℝ E).map_zero]
  exact (InnerProductSpace.toDual ℝ E).injective.eq_iff

/-- At a local minimum of a Euclidean convex composite objective, some outer subgradient
at the inner map's value has Riesz representative annihilated by the adjoint of the
inner Fréchet derivative. -/
theorem exists_subgradient_adjoint_eq_zero
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (xStar : EuclideanSpace ℝ (Fin n))
    (h_localMin : IsLocalMin problem.objective xStar) :
    ∃ lamStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m)),
      lamStar ∈ subdifferentialAt problem.outerFunction (problem.smoothMap xStar) ∧
        (fderiv ℝ problem.smoothMap xStar).adjoint
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm lamStar) =
          (0 : EuclideanSpace ℝ (Fin n)) := by
  let A := fderiv ℝ problem.smoothMap xStar
  let precomp : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) A).comp
      (ContinuousLinearMap.compSL (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
        ℝ (RingHom.id ℝ) (RingHom.id ℝ))
  let T : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) → WeakDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun lamStar ↦ StrongDual.toWeakDual (precomp lamStar)
  let S : Set (WeakDual ℝ (EuclideanSpace ℝ (Fin n))) :=
    T '' subdifferentialAt problem.outerFunction (problem.smoothMap xStar)
  have h_outer_local :
      LocallyLipschitzAt problem.outerFunction (problem.smoothMap xStar) :=
    convexOn_univ_locallyLipschitzAt
      problem.outerFunction (problem.smoothMap xStar) problem.outerFunction_convex
  have h_local_components :
      ∀ i : Fin m, LocallyLipschitzAt (fun y ↦ problem.smoothMap y i) xStar := by
    intro i
    let hcomp :
        ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ problem.smoothMap y i) :=
      ((contDiff_piLp (p := (2 : ENNReal))).1 problem.smoothMap_contDiff) i
    exact hcomp.contDiffAt.locallyLipschitzAt
  have h_local_objective :
      LocallyLipschitzAt problem.objective xStar :=
    locallyLipschitzAt_comp_of_components
      problem.outerFunction problem.smoothMap xStar h_local_components h_outer_local
  have h_zero_mem_clarke :
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈ (∂ᶜ problem.objective) xStar := by
    exact (isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential).mp
      (h_localMin.isClarkeStationaryPoint h_local_objective)
  have h_generator :
      clarkeChainRuleGeneratorSet problem.outerFunction problem.smoothMap xStar = S := by
    simpa [A, S, T, precomp, Set.image_image, ContinuousLinearMap.compSL_apply] using
      clarkeChainRuleGeneratorSet_eq_image_comp_subdifferential
        problem.outerFunction problem.smoothMap xStar
        problem.smoothMap_contDiff problem.outerFunction_convex
  have h_zero_mem_hull :
      (0 : WeakDual ℝ (EuclideanSpace ℝ (Fin n))) ∈ closedConvexHull ℝ S := by
    have h_subset :=
      clarkeDifferential_comp_subset_weakClosedConvexHull
        problem.outerFunction problem.smoothMap xStar h_local_components h_outer_local
    have h_zero_mem_hull_raw :
        (0 : WeakDual ℝ (EuclideanSpace ℝ (Fin n))) ∈
          closedConvexHull ℝ
            (clarkeChainRuleGeneratorSet problem.outerFunction problem.smoothMap xStar) := by
      have h_zero_mem_comp :
          (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈
            (∂ᶜ (fun y ↦ problem.outerFunction (problem.smoothMap y))) xStar := by
        change (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ∈ (∂ᶜ problem.objective) xStar
        exact h_zero_mem_clarke
      exact h_subset ⟨0, h_zero_mem_comp, by simp⟩
    simpa [h_generator] using h_zero_mem_hull_raw
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] WeakDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    StrongDual.toWeakDual.toLinearMap.comp precomp.toLinearMap
  have hS_convex : Convex ℝ S := by
    -- Convexity is inherited from the outer subdifferential through the linear image map.
    have hconv : Convex ℝ (subdifferentialAt problem.outerFunction (problem.smoothMap xStar)) :=
      convex_strongDualSubdifferential (fun y ↦ (problem.outerFunction y : EReal))
        (problem.smoothMap xStar)
    simpa [S, T, L] using hconv.linear_image L
  have hT_cont : Continuous T := by
    exact NormedSpace.Dual.toWeakDual_continuous.comp precomp.continuous
  have hS_compact : IsCompact S := by
    -- Compactness of the outer subdifferential gives closedness in the weak codomain after
    -- pushforward.
    simpa [S, T] using
      (isCompact_subdifferentialAt_of_convexOn
        problem.outerFunction_convex (problem.smoothMap xStar)).image hT_cont
  have hS_closed : IsClosed S := hS_compact.isClosed
  have h_hull_eq : closedConvexHull ℝ S = S := by
    apply le_antisymm
    · exact closedConvexHull_min subset_rfl hS_convex hS_closed
    · exact subset_closedConvexHull (𝕜 := ℝ)
  have h_zero_mem_S : (0 : WeakDual ℝ (EuclideanSpace ℝ (Fin n))) ∈ S := by
    simpa [h_hull_eq] using h_zero_mem_hull
  rcases h_zero_mem_S with ⟨lamStar, hlamStar, hzero⟩
  have h_precomp_zero : precomp lamStar = 0 := by
    apply (StrongDual.toWeakDual_inj _ _).1
    simpa [T] using hzero
  have h_comp_zero : lamStar.comp A = 0 := by
    simpa [precomp, ContinuousLinearMap.compSL_apply] using h_precomp_zero
  have h_adjoint_zero :
      A.adjoint ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm lamStar) =
        (0 : EuclideanSpace ℝ (Fin n)) :=
    (comp_eq_zero_iff_adjoint_riesz_eq_zero A lamStar).1 h_comp_zero
  exact ⟨lamStar, hlamStar, by simpa [A] using h_adjoint_zero⟩

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The derivative of a map in isometric coordinates is its derivative conjugated
by the coordinate maps. -/
private theorem fderiv_conjugated_smoothMap
    (eE : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (eF : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))
    (smoothMap : E → F) (x : E) :
    fderiv ℝ (eF ∘ smoothMap ∘ eE.symm) (eE x) =
      (eF.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ smoothMap x)).comp
        eE.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hcoord :
      fderiv ℝ ((eF ∘ smoothMap) ∘ eE.symm) (eE x) =
        (fderiv ℝ (eF ∘ smoothMap) x).comp eE.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    simpa using
      (ContinuousLinearEquiv.comp_right_fderiv
        (iso := eE.symm.toContinuousLinearEquiv) (f := eF ∘ smoothMap) (x := eE x))
  change fderiv ℝ ((eF ∘ smoothMap) ∘ eE.symm) (eE x) = _
  rw [hcoord, LinearIsometryEquiv.comp_fderiv (iso := eF) (f := smoothMap) (x := x)]

/-- The coordinate composition vanishes exactly when the pulled-back functional
vanishes on the image of the original map. -/
private theorem comp_eq_zero_conjugate_iff
    (eE : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (eF : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))
    (A : E →L[ℝ] F) (lamCoord : StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))) :
    lamCoord.comp ((eF.toContinuousLinearEquiv.toContinuousLinearMap.comp A).comp
      eE.symm.toContinuousLinearEquiv.toContinuousLinearMap) = 0 ↔
      (lamCoord.comp eF.toContinuousLinearEquiv.toContinuousLinearMap).comp A = 0 := by
  constructor
  · intro hcoord
    -- Evaluate the coordinate identity on `eE x` to cancel the inverse chart.
    apply ContinuousLinearMap.ext
    intro x
    have hx := congrArg
      (fun T : StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ↦ T (eE x)) hcoord
    simpa [ContinuousLinearMap.comp_assoc] using hx
  · intro horig
    -- Evaluate the original identity on `eE.symm z` to recover the coordinate version.
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun T : E →L[ℝ] ℝ ↦ T (eE.symm z)) horig
    simpa [ContinuousLinearMap.comp_assoc] using hz

end ConvexComposite

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- For a local minimum `xStar` of a convex outer function composed with a continuously
differentiable inner map between finite-dimensional real inner-product spaces, an outer
subgradient at `smoothMap xStar` has Riesz representative annihilated by the adjoint of the
inner Fréchet derivative at `xStar`. -/
theorem exists_subgradient_adjoint_eq_zero_of_isLocalMin
    (smoothMap : E → F) (outerFunction : F → ℝ) (xStar : E)
    (h_contDiff : ContDiff ℝ 1 smoothMap)
    (h_convex : ConvexOn ℝ Set.univ outerFunction)
    (h_localMin : IsLocalMin (outerFunction ∘ smoothMap) xStar) :
    ∃ lamStar : StrongDual ℝ F,
      lamStar ∈ subdifferentialAt outerFunction (smoothMap xStar) ∧
        (fderiv ℝ smoothMap xStar).adjoint ((InnerProductSpace.toDual ℝ F).symm lamStar) =
          (0 : E) := by
  -- Transport the vanishing composition through orthonormal coordinates, then apply Riesz duality.
  let eE := (stdOrthonormalBasis ℝ E).repr
  let eF := (stdOrthonormalBasis ℝ F).repr
  let problem : ReasLib.ConvexComposite E F := ⟨smoothMap, outerFunction, h_contDiff, h_convex⟩
  let coordProblem := problem.changeCoordinates eE.toContinuousLinearEquiv eF.toContinuousLinearEquiv
  have h_localMin_coord : IsLocalMin coordProblem.objective (eE xStar) := by
    rw [ReasLib.ConvexComposite.objective_changeCoordinates]
    apply IsLocalMin.comp_continuous (g := eE.symm) _ eE.symm.continuousAt
    simpa [problem, ReasLib.ConvexComposite.objective] using h_localMin
  rcases
      ConvexComposite.exists_subgradient_adjoint_eq_zero coordProblem (eE xStar) h_localMin_coord with
    ⟨lamCoord, hlamCoord_mem, hlamCoord_adjoint⟩
  let A : E →L[ℝ] F := fderiv ℝ smoothMap xStar
  have hlamCoord_mem' :
      lamCoord ∈ subdifferentialAt (outerFunction ∘ eF.symm) (eF (smoothMap xStar)) := by
    -- Simplify the coordinate evaluation point to the image of `smoothMap xStar`.
    simpa [coordProblem, ConvexComposite.changeCoordinates, problem, Function.comp] using
      hlamCoord_mem
  let lamStar : StrongDual ℝ F := lamCoord.comp eF.toContinuousLinearEquiv.toContinuousLinearMap
  have hlamStar_mem : lamStar ∈ subdifferentialAt outerFunction (smoothMap xStar) := by
    -- Pull the Euclidean witness back through the codomain isometry.
    exact (eF.toContinuousLinearEquiv.mem_subdifferentialAt_comp_symm_iff
      outerFunction (smoothMap xStar) lamCoord).1
      hlamCoord_mem'
  have hcoord_comp_zero :
      lamCoord.comp (fderiv ℝ (eF ∘ smoothMap ∘ eE.symm) (eE xStar)) = 0 := by
    exact
      (ConvexComposite.comp_eq_zero_iff_adjoint_riesz_eq_zero
        (fderiv ℝ coordProblem.smoothMap (eE xStar)) lamCoord).2 hlamCoord_adjoint
  have hcoord_comp_zero' :
      lamCoord.comp ((eF.toContinuousLinearEquiv.toContinuousLinearMap.comp A).comp
        eE.symm.toContinuousLinearEquiv.toContinuousLinearMap) = 0 := by
    rw [ConvexComposite.fderiv_conjugated_smoothMap eE eF smoothMap xStar] at hcoord_comp_zero
    simpa [A] using hcoord_comp_zero
  have hcomp_zero : lamStar.comp A = 0 := by
    -- Cancel the domain coordinate change and keep only the pulled-back multiplier.
    exact (ConvexComposite.comp_eq_zero_conjugate_iff eE eF A lamCoord).1 hcoord_comp_zero'
  have h_adjoint_zero :
      A.adjoint ((InnerProductSpace.toDual ℝ F).symm lamStar) = (0 : E) := by
    exact (ConvexComposite.comp_eq_zero_iff_adjoint_riesz_eq_zero A lamStar).1 hcomp_zero
  exact ⟨lamStar, hlamStar_mem, by simpa [A] using h_adjoint_zero⟩

end ReasLib
