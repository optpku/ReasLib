/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.OrbitHistory
public import ReasLib.Optimization.Problems.ADMM.SubgradientNormalization
import Mathlib.Tactic.Module

/-!
# Normalizing reduced ADMM around a feasible point

The normalization translates each block by its reference point and
subtracts the affine term given by the common supporting subgradient.
The second block is reflected, and the centered multiplier is divided
by the nonzero relaxation factor.

These changes preserve closed proper convexity, put the zero
position-normal pair in each subgradient graph, and transport the
update laws to the generated positions and normals used by the
finite-memory certificates. Consecutive differences of the scaled
multiplier equal the primal residual.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

open ADMM.FiniteMemory

namespace ADMM.ConvergenceProof

/-- The two recentered and tilted objectives in certificate coordinates, with the
second objective evaluated at the reflected argument. -/
@[expose] noncomputable def reducedNormalizedObjectives {m : ℕ}
    (f g : (Fin m → ℝ) → EReal) (qStar vStar uStar : Fin m → ℝ)
    (b : Block) : (Fin m → ℝ) → EReal :=
  match b with
  | .F => normalizedObjective f qStar (-uStar)
  | .J => fun x ↦ normalizedObjective g vStar (-uStar) (-x)

/-- The standard reduced-coordinate scaling preserves the residual. -/
theorem scaled_multiplier_difference {m : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    (q v u : ℕ → Fin m → ℝ) (uStar : Fin m → ℝ)
    (hrec : ∀ k, u (k + 1) = u k + γ • (q (k + 1) + v (k + 1))) (k : ℕ) :
    γ⁻¹ • (u (k + 1) - uStar) - γ⁻¹ • (u k - uStar) = q (k + 1) + v (k + 1) := by
  rw [← smul_sub]
  have hin : (u (k + 1) - uStar) - (u k - uStar) =
      γ • (q (k + 1) + v (k + 1)) := by rw [hrec]; module
  rw [hin, smul_smul, inv_mul_cancel₀ hγ, one_smul]

/-- For a feasible reference pair, the multiplier recurrence and raw subgradient
relations transport subgradient membership to the generated position and normal
of each recentered block. -/
theorem reduced_normalized_graph {m : ℕ} {γ : ℝ} (hγ : γ ≠ 0)
    {f g : (Fin m → ℝ) → EReal} (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    (q v u : ℕ → Fin m → ℝ) (qStar vStar uStar : Fin m → ℝ)
    (hfeas : qStar + vStar = 0)
    (hrec : ∀ k, u (k + 1) = u k + γ • (q (k + 1) + v (k + 1)))
    (hfirst : ∀ k, IsSubgradientAt f (-v k - u k - q (k + 1)) (q (k + 1)))
    (hsecond : ∀ k, IsSubgradientAt g (-q (k + 1) - u k - v (k + 1)) (v (k + 1))) :
    ∀ b k, IsSubgradientAt (reducedNormalizedObjectives f g qStar vStar uStar b)
      (generatedNormal γ (fun k ↦ -(v k - vStar)) (fun k ↦ γ⁻¹ • (u k - uStar)) b k)
      (generatedPosition (fun k ↦ -(v k - vStar)) (fun k ↦ γ⁻¹ • (u k - uStar)) b k) := by
  intro b k
  have hr := scaled_multiplier_difference hγ q v u uStar hrec k
  have hu : γ • (γ⁻¹ • (u k - uStar)) = u k - uStar := by
    rw [smul_smul, mul_inv_cancel₀ hγ, one_smul]
  have hvStar : vStar = -qStar := eq_neg_of_add_eq_zero_right hfeas
  cases b with
  | F =>
    have h := subgradient_normalized hf qStar (-uStar) (hfirst k)
    have hpos : generatedPosition (fun k ↦ -(v k - vStar))
        (fun k ↦ γ⁻¹ • (u k - uStar)) .F k = q (k + 1) - qStar := by
      dsimp only [generatedPosition]
      rw [hr, hvStar]
      module
    have hnormal : generatedNormal γ (fun k ↦ -(v k - vStar))
        (fun k ↦ γ⁻¹ • (u k - uStar)) .F k =
        (-v k - u k - q (k + 1)) - -uStar := by
      dsimp only [generatedNormal]
      rw [hpos, hu, hvStar]
      module
    simpa only [reducedNormalizedObjectives, hnormal, hpos] using h
  | J =>
    have h := subgradient_reflected (subgradient_normalized hg vStar (-uStar) (hsecond k))
    have hnormal : generatedNormal γ (fun k ↦ -(v k - vStar))
        (fun k ↦ γ⁻¹ • (u k - uStar)) .J k =
        -((-q (k + 1) - u k - v (k + 1)) - -uStar) := by
      dsimp only [generatedNormal]
      rw [hu, hr]
      module
    simpa only [reducedNormalizedObjectives, generatedPosition, hnormal] using h

/-- Both recentered objectives retain closed proper convexity and the zero
KKT graph point. -/
theorem reduced_normalized_data {m : ℕ} {f g : (Fin m → ℝ) → EReal}
    (hf : IsClosedProperConvex f) (hg : IsClosedProperConvex g)
    {qStar vStar uStar : Fin m → ℝ}
    (hfStar : IsSubgradientAt f (-uStar) qStar)
    (hgStar : IsSubgradientAt g (-uStar) vStar) :
    (∀ b, IsClosedProperConvex (reducedNormalizedObjectives f g qStar vStar uStar b)) ∧
      ∀ b, IsSubgradientAt (reducedNormalizedObjectives f g qStar vStar uStar b) 0 0 := by
  constructor
  · intro b
    cases b with
    | F => exact normalizedObjective_closedProperConvex hf hfStar
    | J => exact reflectedObjective_closedProperConvex (normalizedObjective_closedProperConvex hg hgStar)
  · intro b
    cases b with
    | F => exact subgradient_normalized_zero hf hfStar
    | J => simpa only [neg_zero, reducedNormalizedObjectives] using subgradient_reflected (subgradient_normalized_zero hg hgStar)

end ADMM.ConvergenceProof
