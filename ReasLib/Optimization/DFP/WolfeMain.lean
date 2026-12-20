/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HessianLowerBound
public import ReasLib.Optimization.DFP.GlobalConvergence
public import ReasLib.Optimization.DFP.LevelSetGlobalConvergence
public import ReasLib.Optimization.DFP.WolfeCounterexample.ParameterizedTransport
public import ReasLib.Optimization.DFP.WolfeCounterexample.ParameterizedIdentityInitialization
public import ReasLib.Optimization.DFP.WolfeCounterexample.AutomaticMatrixIdentityLiminf
public import ReasLib.Optimization.DFP.PlanarConvergence

/-!
# Convergence and counterexamples for DFP with Wolfe line searches

For `0 < c₁ < 2 / 3 ≤ c₂ < 1`, the counterexamples refute global
weak-Wolfe convergence both with and without initial sublevel-set containment.
In every dimension at least two, there is a strong-Wolfe matrix run with
identity initialization, positive uniform Hessian bounds, and positive
gradient-norm limit inferior.

In the plane, a positive-definite initial inverse Hessian and a uniformly
positive objective Hessian give convergence under either weak or strong Wolfe
conditions provided the Hessian is locally Lipschitz on a neighborhood of the
initial sublevel set. The iterates tend to the unique minimizer and the gradient
norms tend to zero.
-/

public section

open Filter
open scoped Topology

namespace DFP

/-- For coefficients satisfying `0 < c₁`, `c₁ < 2 / 3`, `2 / 3 ≤ c₂`, and `c₂ < 1`, the global weak-Wolfe convergence predicate is false. -/
theorem main_not_globalWeakWolfeConvergence_of_parameterRange
    {c₁ c₂ : ℝ} (hc₁_pos : 0 < c₁)
    (hc₁_lt_two_thirds : c₁ < 2 / 3)
    (hc₂_ge_two_thirds : (2 / 3 : ℝ) ≤ c₂) (hc₂_lt_one : c₂ < 1) :
    ¬ GlobalWeakWolfeConvergenceAt c₁ c₂ := by
  have hdimension : 2 ≤ (2 : ℕ) := by
    norm_num
  obtain ⟨counterexample⟩ :=
    existsStrongWolfeCounterexample_of_dimension_ge_two 2 hdimension
      hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one
  have hlower : (0 : ℝ) < 1 / 2 := by
    norm_num
  have hupper : (1 / 2 : ℝ) ≤ 3 / 2 := by
    norm_num
  exact not_globalWeakWolfeConvergenceAt_of_counterexample
    counterexample.toWolfeCounterexample hdimension hlower hupper

/-- The preceding negative convergence theorem is uniform over all
coefficient pairs satisfying `0 < c₁ < 2 / 3` and `2 / 3 ≤ c₂ < 1`. -/
theorem main_not_globalWeakWolfeConvergence_forall_parameterRange :
    ∀ (c₁ c₂ : ℝ), 0 < c₁ → c₁ < 2 / 3 →
      (2 / 3 : ℝ) ≤ c₂ → c₂ < 1 →
      ¬ GlobalWeakWolfeConvergenceAt c₁ c₂ := by
  intro c₁ c₂ hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one
  exact main_not_globalWeakWolfeConvergence_of_parameterRange
    hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one

/-- For coefficients satisfying `0 < c₁`, `c₁ < 2 / 3`, `2 / 3 ≤ c₂`, and `c₂ < 1`, the level-set global-convergence predicate is false; the required level-set containment is supplied by the Armijo/DFP descent bridge. -/
theorem main_not_levelSetGlobalWeakWolfeConvergence_of_parameterRange
    {c₁ c₂ : ℝ} (hc₁_pos : 0 < c₁)
    (hc₁_lt_two_thirds : c₁ < 2 / 3)
    (hc₂_ge_two_thirds : (2 / 3 : ℝ) ≤ c₂) (hc₂_lt_one : c₂ < 1) :
    ¬ LevelSetGlobalWeakWolfeConvergenceAt c₁ c₂ := by
  have hdimension : 2 ≤ (2 : ℕ) := by
    norm_num
  obtain ⟨counterexample⟩ :=
    existsStrongWolfeCounterexample_of_dimension_ge_two 2 hdimension
      hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one
  have hlower : (0 : ℝ) < 1 / 2 := by
    norm_num
  have hupper : (1 / 2 : ℝ) ≤ 3 / 2 := by
    norm_num
  exact not_levelSetGlobalWeakWolfeConvergenceAt_of_counterexample
    counterexample.toWolfeCounterexample hdimension hlower hupper

/-- The level-set global-convergence predicate is false for every coefficient pair satisfying `0 < c₁`, `c₁ < 2 / 3`, `2 / 3 ≤ c₂`, and `c₂ < 1`. -/
theorem main_not_levelSetGlobalWeakWolfeConvergence_forall_parameterRange :
    ∀ (c₁ c₂ : ℝ), 0 < c₁ → c₁ < 2 / 3 →
      (2 / 3 : ℝ) ≤ c₂ → c₂ < 1 →
      ¬ LevelSetGlobalWeakWolfeConvergenceAt c₁ c₂ := by
  intro c₁ c₂ hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one
  exact main_not_levelSetGlobalWeakWolfeConvergence_of_parameterRange
    hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one

/-- A predicate asserting global weak-Wolfe convergence for every coefficient pair satisfying `0 < c₁`, `c₁ < 2 / 3`, `2 / 3 ≤ c₂`, and `c₂ < 1`. -/
def PaperRangeGlobalWeakWolfeConvergence : Prop :=
  ∀ (c₁ c₂ : ℝ), 0 < c₁ → c₁ < 2 / 3 →
    (2 / 3 : ℝ) ≤ c₂ → c₂ < 1 →
    GlobalWeakWolfeConvergenceAt c₁ c₂

/-- The predicate asserting global weak-Wolfe convergence under the stated coefficient inequalities is false. -/
theorem not_PaperRangeGlobalWeakWolfeConvergence :
    ¬ PaperRangeGlobalWeakWolfeConvergence := by
  intro hGlobal
  have hc₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have hc₁Upper : (1 / 4 : ℝ) < 2 / 3 := by norm_num
  have hc₂Lower : (2 / 3 : ℝ) ≤ 3 / 4 := by norm_num
  have hc₂Upper : (3 / 4 : ℝ) < 1 := by norm_num
  exact main_not_globalWeakWolfeConvergence_of_parameterRange
    hc₁ hc₁Upper hc₂Lower hc₂Upper (hGlobal _ _ hc₁ hc₁Upper hc₂Lower hc₂Upper)

/-- A predicate asserting level-set global weak-Wolfe convergence for every coefficient pair satisfying `0 < c₁`, `c₁ < 2 / 3`, `2 / 3 ≤ c₂`, and `c₂ < 1`. -/
def PaperRangeLevelSetGlobalWeakWolfeConvergence : Prop :=
  ∀ (c₁ c₂ : ℝ), 0 < c₁ → c₁ < 2 / 3 →
    (2 / 3 : ℝ) ≤ c₂ → c₂ < 1 →
    LevelSetGlobalWeakWolfeConvergenceAt c₁ c₂

/-- The level-set convergence predicate under the stated coefficient inequalities is false. -/
theorem not_PaperRangeLevelSetGlobalWeakWolfeConvergence :
    ¬ PaperRangeLevelSetGlobalWeakWolfeConvergence := by
  intro hGlobal
  have hc₁ : (0 : ℝ) < 1 / 4 := by norm_num
  have hc₁Upper : (1 / 4 : ℝ) < 2 / 3 := by norm_num
  have hc₂Lower : (2 / 3 : ℝ) ≤ 3 / 4 := by norm_num
  have hc₂Upper : (3 / 4 : ℝ) < 1 := by norm_num
  exact main_not_levelSetGlobalWeakWolfeConvergence_of_parameterRange
    hc₁ hc₁Upper hc₂Lower hc₂Upper
    (hGlobal _ _ hc₁ hc₁Upper hc₂Lower hc₂Upper)

/-- Under the stated coefficient inequalities, an explicit counterexample together with the factorization, Loewner-order, and positive gradient-map bounds yields an identity-initialized strong-Wolfe operator certificate. -/
theorem identityInitializedStrongWolfe_of_parameterRange
    (n : ℕ) {c₁ c₂ a b q : ℝ}
    (counterexample : StrongWolfeCounterexample
      (Fin n) (1 / 2) (3 / 2) c₁ c₂)
    (hc₁_pos : 0 < c₁) (hc₁_lt_two_thirds : c₁ < 2 / 3)
    (hc₂_ge_two_thirds : (2 / 3 : ℝ) ≤ c₂) (hc₂_lt_one : c₂ < 1)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (factor : (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (counterexample.iteration.inverseHessian 0) =
      L.toContinuousLinearMap.pushforward 1)
    (lowerMap : a • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) ≤ L.toContinuousLinearMap.pullback 1)
    (upperMap : L.toContinuousLinearMap.pullback 1 ≤
      b • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hq : 0 < q)
    (gradientMapLower : q • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) ≤ L.toContinuousLinearMap.pushforward 1) :
    Nonempty (WolfeCounterexample.IdentityInitializedStrongWolfeOperatorCertificate
      (Fin n) ((1 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) c₁ c₂) := by
  exact WolfeCounterexample.identityInitializedStrongWolfe_of_dimension_ge_two
    n counterexample hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one
    L factor lowerMap upperMap hq gradientMapLower

/-- For every coefficient pair satisfying `0 < c₁`, `c₁ < 2 / 3`, `2 / 3 ≤ c₂`, and `c₂ < 1`, and every dimension `n ≥ 2`, an initial positive-definite matrix yields a matrix identity-initialized strong-Wolfe certificate with positive ordered Hessian bounds and the associated `liminf` conclusion. -/
theorem existsMatrixIdentityLiminfStrongWolfe_of_parameterRange
    (n : ℕ) (hn : 2 ≤ n) {c₁ c₂ : ℝ}
    (hc₁_pos : 0 < c₁) (hc₁_lt_two_thirds : c₁ < 2 / 3)
    (hc₂_ge_two_thirds : (2 / 3 : ℝ) ≤ c₂) (hc₂_lt_one : c₂ < 1) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      Nonempty (WolfeCounterexample.MatrixIdentityLiminfStrongWolfeCertificate
        n m M c₁ c₂) := by
  obtain ⟨counterexample⟩ :=
    existsStrongWolfeCounterexample_of_dimension_ge_two n hn
      hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one
  exact WolfeCounterexample.exists_matrixIdentityLiminfStrongWolfe_of_initialPosDef
    hn counterexample hc₁_pos hc₁_lt_two_thirds hc₂_ge_two_thirds hc₂_lt_one

/-- Planar DFP data with positive-definite initialization converge under weak-Wolfe conditions when the objective has the stated strong-convexity lower bound and locally Lipschitz Hessian near the initial sublevel; the limit is the unique minimizer and the gradient norms tend to zero. -/
theorem main_planarWeakWolfeConvergence
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hNeighborhood : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
      {z | f z ≤ f (x 0)} ⊆ U ∧ LocallyLipschitzOn U (fderiv ℝ (gradient f))) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧ (∀ z, f z ≤ f xstar → z = xstar) ∧
      Tendsto x atTop (𝓝 xstar) ∧
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  obtain ⟨xstar, hresult, _⟩ := PlanarConvergence.rawOrbitConvergenceOfNeighborhood
    orbit hf hμ hHessian hH₀ hWolfe hNeighborhood
  have hstrict := (hf.strongConvexOn_of_hessian_lower_bound f μ hHessian).strictConvexOn hμ
  refine ⟨xstar, hresult.1, ?_, hresult.2⟩
  intro z hz
  have hminz : IsMinOn f Set.univ z := fun w _ ↦ hz.trans (hresult.1 w)
  have hminstar : IsMinOn f Set.univ xstar := fun w _ ↦ hresult.1 w
  exact hstrict.eq_of_isMinOn hminz hminstar (Set.mem_univ z) (Set.mem_univ xstar)

/-- Strong-Wolfe conditions imply the weak-Wolfe conditions needed for planar convergence when Armijo descent follows from the Hessian lower bound and strong convexity; consequently the iterates converge to the unique minimizer and their gradient norms tend to zero. -/
theorem main_planarStrongWolfeConvergence
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsStrongWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hNeighborhood : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
      {z | f z ≤ f (x 0)} ⊆ U ∧ LocallyLipschitzOn U (fderiv ℝ (gradient f))) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧ (∀ z, f z ≤ f xstar → z = xstar) ∧
      Tendsto x atTop (𝓝 xstar) ∧
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hWeak (k : ℕ) : LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k) := by
    apply (hWolfe k).toWeakWolfe
    exact PlanarConvergence.armijoDescentOfHessianLowerBound hf hμ hHessian
      ((hWolfe k).c₁_lt_c₂.trans (hWolfe k).c₂_lt_one) (hWolfe k).armijo
  exact main_planarWeakWolfeConvergence orbit hf hμ hHessian hH₀ hWeak hNeighborhood

end DFP
