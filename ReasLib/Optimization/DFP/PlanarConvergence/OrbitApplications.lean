/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Defs
public import ReasLib.Optimization.DFP.PlanarConvergence
public import ReasLib.Optimization.DFP.StrongWolfeCounterexample

/-!
# Convergence of planar DFP orbits

For a twice continuously differentiable planar objective with a uniformly
positive Hessian, a locally Lipschitz Hessian near the initial sublevel set,
and a positive-definite initial inverse Hessian, weak or strong Wolfe steps
give convergence to the unique global minimizer and vanishing gradient norms.
A stationary iterate already equals that minimizer and starts a constant tail.
For weak Wolfe steps, three continuous derivatives supply the required local
Lipschitz regularity.
-/

open Filter
open scoped Topology

namespace DFP.PlanarConvergence

/-- A convergent minimizing sequence has a limit that is unique among all global minimizers. -/
private theorem limitWithUniqueMinimizer
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin 2)} {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hraw : ∃! xstar, (∀ z, f xstar ≤ f z) ∧ Tendsto x atTop (𝓝 xstar) ∧
      Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0)) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧
      (∀ y, (∀ z, f y ≤ f z) → y = xstar) ∧ Tendsto x atTop (𝓝 xstar) ∧
        Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  obtain ⟨xstar, hresult, _⟩ := hraw
  obtain ⟨zstar, _, hunique⟩ :=
    DFP.PlanarConvergence.existsUniqueGlobalMinimizerOfHessian hf hμ hHessian
  refine ⟨xstar, hresult.1, ?_, hresult.2⟩
  intro y hy
  exact (hunique y hy).trans (hunique xstar hresult.1).symm

/-- A stationary iterate is a global minimizer and the total orbit continuation is constant thereafter. -/
public theorem planarStationaryTail
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    {K : ℕ} (hHit : gradient f (x K) = 0) :
    (∀ z, f (x K) ≤ f z) ∧
      (∀ y, (∀ z, f y ≤ f z) → y = x K) ∧
        ∀ k, K ≤ k → x k = x K := by
  have hg : g K = 0 := (orbit.gradientAt K).gradient.symm.trans hHit
  have hmin := DFP.PlanarConvergence.stationaryPointMinimizes hf hμ hHessian hHit
  obtain ⟨xstar, _, hunique⟩ :=
    DFP.PlanarConvergence.existsUniqueGlobalMinimizerOfHessian hf hμ hHessian
  refine ⟨hmin, ?_, ?_⟩
  · intro y hy
    exact (hunique y hy).trans (hunique (x K) hmin).symm
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact DFP.PlanarConvergence.rawOrbitStationaryTail orbit hg j

/-- For a DFP orbit with positive initial matrix, globally positive Hessian, weak Wolfe steps, and locally Lipschitz Hessian on a neighborhood of the initial level set, the iterates converge to the unique global minimizer and their gradient norms tend to zero. -/
public theorem planarConvergence
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hNeighborhood : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
      {z | f z ≤ f (x 0)} ⊆ U ∧ LocallyLipschitzOn U (fderiv ℝ (gradient f))) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧
      (∀ y, (∀ z, f y ≤ f z) → y = xstar) ∧ Tendsto x atTop (𝓝 xstar) ∧
        Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  exact limitWithUniqueMinimizer hf hμ hHessian
    (DFP.PlanarConvergence.rawOrbitConvergenceOfNeighborhood
      orbit hf hμ hHessian hH₀ hWolfe hNeighborhood)

/-- A convergent DFP orbit either reaches its minimizer at a stationary iterate with constant tail, or remains nonstationary while converging with vanishing gradient norm. -/
public theorem planarConvergenceCases
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hNeighborhood : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
      {z | f z ≤ f (x 0)} ⊆ U ∧ LocallyLipschitzOn U (fderiv ℝ (gradient f))) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧ (∀ y, (∀ z, f y ≤ f z) → y = xstar) ∧
      ((∃ K : ℕ, gradient f (x K) = 0 ∧ x K = xstar ∧ ∀ k, K ≤ k → x k = xstar) ∨
        ((∀ k, gradient f (x k) ≠ 0) ∧ Tendsto x atTop (𝓝 xstar) ∧
          Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0))) := by
  classical
  obtain ⟨xstar, hmin, hunique, hpoint, hgradient⟩ :=
    planarConvergence orbit hf hμ hHessian hH₀ hWolfe hNeighborhood
  refine ⟨xstar, hmin, hunique, ?_⟩
  by_cases hhit : ∃ K, gradient f (x K) = 0
  · obtain ⟨K, hHit⟩ := hhit
    have htail := planarStationaryTail orbit hf hμ hHessian hHit
    have hK : x K = xstar := hunique (x K) htail.1
    left
    exact ⟨K, hHit, hK, fun k hk ↦ (htail.2.2 k hk).trans hK⟩
  · right
    refine ⟨?_, hpoint, hgradient⟩
    intro k hk
    exact hhit ⟨k, hk⟩

/-- Strong Wolfe steps imply the same planar convergence conclusion via the canonical strong-to-weak transport and descent estimate. -/
public theorem planarStrongWolfeConvergence
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsStrongWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hNeighborhood : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
      {z | f z ≤ f (x 0)} ⊆ U ∧ LocallyLipschitzOn U (fderiv ℝ (gradient f))) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧
      (∀ y, (∀ z, f y ≤ f z) → y = xstar) ∧ Tendsto x atTop (𝓝 xstar) ∧
        Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have hWeak (k : ℕ) : LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k) := by
    apply (hWolfe k).toWeakWolfe
    exact DFP.PlanarConvergence.armijoDescentOfHessianLowerBound hf hμ hHessian
      ((hWolfe k).c₁_lt_c₂.trans (hWolfe k).c₂_lt_one) (hWolfe k).armijo
  exact planarConvergence orbit hf hμ hHessian hH₀ hWeak hNeighborhood

/-- C³ regularity yields the planar convergence conclusion under the global Hessian bound and weak Wolfe steps. -/
public theorem planarConvergenceOfC3
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 3 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k)) :
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧
      (∀ y, (∀ z, f y ≤ f z) → y = xstar) ∧ Tendsto x atTop (𝓝 xstar) ∧
        Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0) := by
  have htwoThree : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  exact limitWithUniqueMinimizer (hf.of_le htwoThree) hμ hHessian
    (DFP.PlanarConvergence.rawOrbitConvergenceOfC3 orbit hf hμ hHessian hH₀ hWolfe)


end DFP.PlanarConvergence
