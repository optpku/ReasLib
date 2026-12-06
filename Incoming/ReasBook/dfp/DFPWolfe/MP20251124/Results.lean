/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import ReasLib.Optimization.DFP.Polar.General.Counterexample
public import ReasLib.Optimization.DFP.Polar.SearchStep
public import ReasLib.Optimization.DFP.Polar.Normalized.AngularScale
public import ReasLib.Optimization.DFP.Polar.TwoCycle.Rational
public import ReasLib.Optimization.DFP.PlanarConvergence.OrbitApplications
public import ReasLib.Optimization.DFP.PlanarConvergence.SecantDegeneration

/-!
# Polar DFP results

This module records the statements on the polar counterexample, planar weak-Wolfe convergence,
and the associated search, cycle, and realization estimates.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace DFPWolfe.MP20251124

open DFP.Polar.General

/- dfp | Fixed polar recurrence and cycle | DFPWolfe.MP20251124.Results
Theorem 1 of `20251124-DFP/MP.zip`: the general polar counterexample
certificate, including the sharp initial-level-set Hölder obstruction. -/
#check (_root_.DFP.Polar.General.existsStrongWolfeCounterexample :
  ∀ (n : ℕ) (hn : 2 ≤ n) (c1 c2 ε β : ℝ)
    (hc1 : 0 < c1) (hc12 : c1 < c2) (hc2 : c2 < 1)
    (hε : ε ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1),
    ∃ w : DFP.StrongWolfeCounterexample (Fin n) (1 / 2) (3 / 2) c1 c2,
      Transport.CounterexampleProperties β ε w
        (DFP.Polar.OrthogonalExtension.planeEmbedding n hn))

/- Theorem 2 of `20251124-DFP/MP.zip`: planar weak-Wolfe convergence
under local Lipschitz continuity of the Hessian. -/
#check (_root_.DFP.PlanarConvergence.planarConvergenceCases :
  ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℕ → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin 2)} {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (orbit : DFP.IsOrbit f α x g H) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hμ : 0 < μ)
    (hHessian : ∀ z v, μ * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v)
    (hH₀ : (H 0).PosDef)
    (hWolfe : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ f (x k) (x (k + 1) - x k))
    (hNeighborhood : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧
      {z | f z ≤ f (x 0)} ⊆ U ∧ LocallyLipschitzOn U (fderiv ℝ (gradient f))),
    ∃ xstar, (∀ z, f xstar ≤ f z) ∧ (∀ y, (∀ z, f y ≤ f z) → y = xstar) ∧
      ((∃ K : ℕ, gradient f (x K) = 0 ∧ x K = xstar ∧ ∀ k, K ≤ k → x k = xstar) ∨
        ((∀ k, gradient f (x k) ≠ 0) ∧ Tendsto x atTop (𝓝 xstar) ∧
          Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (𝓝 0))))

/- Lemma 3 of `20251124-DFP/MP.zip`: the exact polar step interface.
The source search step, positive step length, inverse DFP update, and raw
matrix recurrence are exposed on one actual `Parameters` orbit. -/
#check (_root_.DFP.Polar.General.Parameters.physicalStep :
  ∀ (p : Parameters) (hβ : 0 < p.beta)
    (hstart : 0 < p.startIndex) (k : ℕ)
    (hZ : (p.matrix k).PosDef) (hC : 0 < p.matrix k 0 1)
    (hsin : 0 < Real.sin (p.angleIncrement k))
    (hr : 0 < p.radiusRatio k)
    (hbalance : p.radius k = p.radiusRatio k * p.radius (k + 1))
    (hrNext : 0 < p.radius (k + 1))
    (hσ : 0 < DFP.Polar.sigmaOf (p.matrix k) (p.angleIncrement k)
      (p.zeta k) (p.zeta (k + 1))),
    p.matrix (k + 1) = DFP.Polar.matrixStep (p.matrix k) (p.angleIncrement k)
        (p.zeta k) (p.zeta (k + 1)) ∧
      0 < p.stepLength k ∧
      WithLp.ofLp (p.point (k + 1) - p.point k) =
        (-p.stepLength k) •
          (p.inverseHessian k *ᵥ WithLp.ofLp (p.gradients k)) ∧
      0 < WithLp.ofLp (p.point (k + 1) - p.point k) ⬝ᵥ
        WithLp.ofLp (p.gradients (k + 1) - p.gradients k) ∧
      p.inverseHessian (k + 1) = Matrix.inverseDFPUpdate (p.inverseHessian k)
        (WithLp.ofLp (p.point (k + 1) - p.point k))
        (WithLp.ofLp (p.gradients (k + 1) - p.gradients k)))

/- Helper for `lem:polar-dfp`: the explicit polar search step and its
 positive coefficient for one feasible source stage. -/
#check (_root_.DFP.Polar.PhysicalRealization.positive_search_step :
  ∀ (Z : Matrix (Fin 2) (Fin 2) ℝ)
     (θ δ r rNext ζ : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
     (hζ : 0 < ζ) (hsin : 0 < Real.sin δ) (hW : 0 < DFP.Polar.radiusRatioOf Z δ)
     (hr : rNext * DFP.Polar.radiusRatioOf Z δ = r),
     0 < Z.det * Real.sin δ / (ζ * Z 0 1 * DFP.Polar.radiusRatioOf Z δ) ∧
       WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
         r • DFP.Polar.polarUnit θ) =
         (-(Z.det * Real.sin δ /
           (ζ * Z 0 1 * DFP.Polar.radiusRatioOf Z δ))) •
           ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
             (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
             WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ))))

/-- Helper for `lem:polar-dfp`: a positive polar secant scalar gives the
strict physical curvature and hence the nonzero DFP denominator. -/
theorem lemma3_polarSecantPairing_pos (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ ζNext : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hζ : 0 < ζ) (hsin : 0 < Real.sin δ)
    (hW : 0 < DFP.Polar.radiusRatioOf Z δ)
    (hr : rNext * DFP.Polar.radiusRatioOf Z δ = r)
    (hrNext : 0 < rNext)
    (hσ : 0 < DFP.Polar.sigmaOf Z δ ζ ζNext) :
    0 <
      WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
        r • DFP.Polar.polarUnit θ) ⬝ᵥ
        WithLp.ofLp (ζNext • (rNext • DFP.Polar.polarUnit (θ + δ)) -
          ζ • (r • DFP.Polar.polarUnit θ)) := by
  exact DFP.Polar.PhysicalRealization.secant_pairing_pos Z θ δ r rNext ζ ζNext
    hr hrNext hsin hσ

/-- Helper for `lem:polar-dfp`: the positive polar secant scalar makes the
inverse DFP update agree with the prescribed rotated matrix update. -/
theorem lemma3_polarInverseUpdate (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ ζNext : ℝ) (hZ : Z.PosDef) (hsin : 0 < Real.sin δ)
    (hr : rNext * DFP.Polar.radiusRatioOf Z δ = r)
    (hrNext : 0 < rNext)
    (hσ : 0 < DFP.Polar.sigmaOf Z δ ζ ζNext) :
    DFP.Polar.rotationMatrix (θ + δ) *
        (DFP.Polar.matrixStep Z δ ζ ζNext)⁻¹ *
        (DFP.Polar.rotationMatrix (θ + δ)).transpose =
      Matrix.inverseDFPUpdate
        (DFP.Polar.rotationMatrix θ * Z⁻¹ *
          (DFP.Polar.rotationMatrix θ).transpose)
        (WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
          r • DFP.Polar.polarUnit θ))
        (WithLp.ofLp (ζNext • (rNext • DFP.Polar.polarUnit (θ + δ)) -
          ζ • (r • DFP.Polar.polarUnit θ))) := by
  exact DFP.Polar.PhysicalRealization.physicalInverseHessian_step Z θ δ r rNext ζ ζNext
    hr hZ hrNext hsin hσ

/-- Helper for `lem:polar-dfp`: a nonzero search direction has a unique scalar
step coefficient. -/
theorem lemma3_stepCoefficient_unique {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) {α₁ α₂ : ℝ}
    (hα : (-α₁) • v = (-α₂) • v) : α₁ = α₂ := by
  exact neg_injective (smul_left_injective ℝ hv hα)

/- Helper for `lem:polar-dfp`: the source radius balance is equivalent to
the multiplicative radius recurrence used by the actual parameter sequence. -/
#check (_root_.DFP.Polar.General.Parameters.radiusBalance_iff :
  ∀ (p : Parameters) (k : ℕ)
    (hW : 0 < p.radiusRatio k),
    p.radius k = p.radiusRatio k * p.radius (k + 1) ↔
      p.radius (k + 1) = p.radius k / p.radiusRatio k)

/-- Helper for `lem:polar-dfp`: the geometric radius balance is exactly the
paper's scalar condition `r = rNext * (cos δ + h sin δ)`. -/
theorem lemma3_radiusCondition_iff (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (δ r rNext : ℝ) :
    rNext * DFP.Polar.radiusRatioOf Z δ = r ↔
      r = rNext * (Real.cos δ + (Z 1 1 / Z 0 1) * Real.sin δ) := by
  rw [DFP.Polar.radiusRatioOf_def, DFP.Polar.omegaOf_def]
  exact eq_comm

/- Helper for `lem:polar-dfp`: the geometric chord in the current polar
frame, without imposing the radius condition. -/
#check (_root_.DFP.Polar.PhysicalRealization.chord_coordinates :
  ∀ (θ δ r rNext : ℝ),
    WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
      r • DFP.Polar.polarUnit θ) =
      DFP.Polar.rotationMatrix θ *ᵥ
        ![rNext * Real.cos δ - r, rNext * Real.sin δ])

/- Helper for `lem:polar-dfp`: a physical search equation implies the
radial and tangential coordinate equations. -/
#check (_root_.DFP.Polar.PhysicalRealization.search_coordinates :
  ∀ (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ α : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hsearch : WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
      r • DFP.Polar.polarUnit θ) = (-α) •
        ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
          (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
          WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ)))),
    rNext * Real.cos δ - r =
        -(α * (ζ * r * Z 0 1 / Z.det)) * DFP.Polar.omegaOf Z ∧
      rNext * Real.sin δ = α * (ζ * r * Z 0 1 / Z.det))

/- Helper for `lem:polar-dfp`: the actual search equation forces both the
radius ratio and the explicit step coefficient. -/
#check (_root_.DFP.Polar.PhysicalRealization.search_determines_radius_and_step :
  ∀ (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ α : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hr : 0 < r) (hrNext : 0 < rNext) (hζ : 0 < ζ)
    (hsearch : WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
      r • DFP.Polar.polarUnit θ) = (-α) •
        ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
          (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
          WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ)))),
    r / rNext = DFP.Polar.radiusRatioOf Z δ ∧
      α = Z.det * Real.sin δ / (ζ * Z 0 1 * (r / rNext)))

/- Lemma 3(i) of `20251124-DFP/MP.zip`: under the paper's positivity
conditions, a positive physical search step exists exactly for the prescribed
radius ratio; its coefficient is explicit and unique. -/
#check (_root_.DFP.Polar.PhysicalRealization.exists_positive_search_step_iff :
  ∀ (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hr : 0 < r) (hrNext : 0 < rNext) (hζ : 0 < ζ)
    (hδ : 0 < δ) (hδπ : δ < Real.pi),
    (∃ α : ℝ, 0 < α ∧
      WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
        r • DFP.Polar.polarUnit θ) = (-α) •
          ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
            (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
            WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ)))) ↔
      r / rNext = Real.cos δ + (Z 1 1 / Z 0 1) * Real.sin δ)

/-- Helper for `lem:polar-dfp`: every physical search coefficient is the
paper's explicit value, so any two such coefficients are equal. -/
theorem lemma3_stepFormulaAndUniqueness (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (θ δ r rNext ζ α : ℝ) (hZ : Z.PosDef) (hC : 0 < Z 0 1)
    (hr : 0 < r) (hrNext : 0 < rNext) (hζ : 0 < ζ)
    (hsearch : WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
      r • DFP.Polar.polarUnit θ) = (-α) •
        ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
          (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
          WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ)))) :
    α = Z.det * Real.sin δ / (ζ * Z 0 1 * (r / rNext)) ∧
      ∀ α' : ℝ, WithLp.ofLp (rNext • DFP.Polar.polarUnit (θ + δ) -
        r • DFP.Polar.polarUnit θ) = (-α') •
          ((DFP.Polar.rotationMatrix θ * Z⁻¹ *
            (DFP.Polar.rotationMatrix θ).transpose) *ᵥ
            WithLp.ofLp (ζ • (r • DFP.Polar.polarUnit θ))) → α' = α := by
  have hformula := (DFP.Polar.PhysicalRealization.search_determines_radius_and_step Z θ δ r rNext ζ α
    hZ hC hr hrNext hζ hsearch).2
  refine ⟨hformula, ?_⟩
  intro α' hsearch'
  exact (DFP.Polar.PhysicalRealization.search_determines_radius_and_step Z θ δ r rNext ζ α'
    hZ hC hr hrNext hζ hsearch').2.trans hformula.symm

/-- Support witness for Theorem 4 of `20251124-DFP/MP.zip`: the existing
general source construction at the paper's fixed Wolfe pair and exponent.
Its structure retains the objective, orbit, and regularity certificates. -/
theorem theorem4_concrete :
    Nonempty (PlanarConstruction (1 / 4) (1 / 2) (1 / 2) (1 / 2)) := by
  exact existsPlanarConstruction (1 / 4) (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Lemma 5 of `20251124-DFP/MP.zip`: the fixed limiting polar stages close
the explicit even and odd reference states. -/
theorem lemma5_fixedSingleLimit :
    DFP.Polar.Normalized.leadingStage (1 : ℝ) (DFP.Polar.RationalCycle.evenState 1 1 (1 / 3)) =
        DFP.Polar.RationalCycle.oddState 1 1 (1 / 3) ∧
      DFP.Polar.Normalized.leadingStage (1 : ℝ) (DFP.Polar.RationalCycle.oddState 1 1 (1 / 3)) =
        DFP.Polar.RationalCycle.evenState 1 1 (1 / 3) := by
  have hcycle : DFP.Polar.RationalCycle.IsRegular (1 : ℝ) 1 (1 / 3) := by
    constructor <;> norm_num
  exact ⟨DFP.Polar.RationalCycle.evenToOdd hcycle, DFP.Polar.RationalCycle.oddToEven hcycle⟩

/-- Lemma 5 of `20251124-DFP/MP.zip`: the one-step normalized map has the
explicit limiting formula for every nonzero angular coefficient and every state
with a nonzero off-diagonal coordinate. -/
theorem lemma5_fixedSingleLimit_general (a : ℝ) (x : ℝ × ℝ × ℝ)
    (ha : a ≠ 0) (hC : x.2.1 ≠ 0) :
    Tendsto (fun t : ℝ ↦ DFP.Polar.Normalized.AngularScale.stage a t x 1 1) (𝓝 0)
      (𝓝 (DFP.Polar.Normalized.leadingStage a x)) := by
  exact Normalized.stage_tendsto_leading a x (fun _ ↦ 1) (fun _ ↦ 1) ha hC
    analyticAt_const analyticAt_const rfl rfl

/- Source-facing analytic-path form of `lem:fixed-single-limit`: analytic
gradient factors that equal one at zero scale have the same canceled-stage
limit as the unit-factor path. -/
#check (_root_.DFP.Polar.General.Normalized.stage_tendsto_leading :
  ∀ (a : ℝ) (x : ℝ × ℝ × ℝ)
    (ζ η : ℝ → ℝ) (ha : a ≠ 0) (hC : x.2.1 ≠ 0)
    (hζ : AnalyticAt ℝ ζ 0) (hη : AnalyticAt ℝ η 0)
    (hζ0 : ζ 0 = 1) (hη0 : η 0 = 1),
    Tendsto (fun t : ℝ ↦ DFP.Polar.Normalized.AngularScale.stage a t x (ζ t) (η t)) (𝓝 0)
      (𝓝 (DFP.Polar.Normalized.leadingStage a x)))

/- Helper for lem:fixed-single-limit: the canceled normalized stage at zero
scale is the explicit limiting map used in the manuscript. -/
#check (_root_.DFP.Polar.Normalized.AngularScale.stage_zero :
  ∀ (a : ℝ) (x : ℝ × ℝ × ℝ),
    DFP.Polar.Normalized.AngularScale.stage a 0 x 1 1 = DFP.Polar.Normalized.leadingStage a x)

/- Helper for lem:fixed-cycle: the two-stage normalized source map has the
analytic interface used for the fixed-cycle perturbation argument. -/
#check (_root_.DFP.Polar.General.Parameters.cycleMap_analyticAt :
  ∀ (p : Parameters) (hβ : 0 < p.beta)
    (x : ℝ × ℝ × ℝ) (hφ : AnalyticAt ℝ p.feedbackPotential x.1)
    (hC : x.2.1 ≠ 0)
    (hCNext : (DFP.Polar.Normalized.leadingStage (p.evenAngleFactor 0) x).2.1 ≠ 0),
    AnalyticAt ℝ
      (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
        Normalized.map p.beta p.evenAngleFactor p.oddAngleFactor
          p.feedbackPotential z.1.1 z.1.2 z.2)
      ((0, 0), x))

/- General-family support for `lem:fixed-cycle`: the normalized two-step map has
the uniform local fast, slow, and regularity estimates used by the
continuation argument. -/
#check (_root_.DFP.Polar.General.Continuation.exists_localCycleBounds :
  ∀ (p : Parameters) (hβ : 0 < p.beta),
    ∃ C > 0, ∃ r > 0, ∃ ρ > 0, ∃ ε > 0,
      Continuation.LocalCycleBounds p C r ρ ε)

/- General-family support for `lem:fixed-cycle`: the normalized recurrence has a
uniform trajectory bound before the starting index is chosen. -/
#check (_root_.DFP.Polar.General.Continuation.existsTrajectoryBounds :
  ∀ (p : Parameters) (hβ : 0 < p.beta) (hβone : p.beta < 1),
    ∃ N > 0, ∃ M > 0, ∃ J : ℕ, 0 < J ∧
      ∀ j0 : ℕ, J ≤ j0 → Continuation.TrajectoryBounds p j0 N M)

/-- General-family support for `lem:fixed-continuation`: the parameterized recurrence remains feasible
for every later index and its odd phase has a uniform transverse estimate. -/
theorem lemma7_fixedContinuation (p : Parameters) (hβ : 0 < p.beta) (hβone : p.beta < 1) :
    ∃ N > 0, ∃ M > 0, ∃ K : ℝ, 0 < K ∧ ∃ J : ℕ, 0 < J ∧ ∀ j0 : ℕ, J ≤ j0 →
      Continuation.TrajectoryBounds p j0 N M ∧
        (∀ j : ℕ,
          Continuation.fastSize p (Continuation.stateAt p j0 j) ≤
              N / ((j0 + j : ℕ) : ℝ) ∧
            |Continuation.slowError p (Continuation.stateAt p j0 j)| ≤
              M * scale p.beta j0 j ^ (1 - p.beta)) ∧
        (∀ k : ℕ, Continuation.RawFeasible (p.withStartIndex j0) k) ∧
        ∀ j : ℕ,
          ‖(p.withStartIndex j0).normalizedOddState j -
              p.oddReference (Continuation.stateAt p j0 j).1‖ ≤
            K / ((j0 + j : ℕ) : ℝ) := by
  obtain ⟨N, hN, M, hM, K, hK, J, hJ, h⟩ :=
    Continuation.existsContinuationEstimates p hβ hβone
  refine ⟨N, hN, M, hM, K, hK, J, hJ, ?_⟩
  intro j0 hj0
  obtain ⟨htrajectory, hraw, hodd⟩ := h j0 hj0
  refine ⟨htrajectory, ?_, hraw, hodd⟩
  intro j
  exact ⟨htrajectory.fast_bound j, htrajectory.slow_bound j⟩

/- General-family support for `lem:fixed-geometry`: the parameterized orbit has uniform
separation, linear step bounds and the complete unit-circle cluster set. -/
#check (_root_.DFP.Polar.General.ActualGeometry.existsSourceGeometry :
  ∀ (p : Parameters) (hβ : 0 < p.beta) (hβone : p.beta < 1),
    ∃ N > 0, ∃ M > 0, ∃ B > 0, ∃ K > 0, ∃ c > 0, ∃ U > 0,
      ∃ a > 0, ∃ b > 0, ∃ s > 0, ∃ V > 0, ∃ J : ℕ, 0 < J ∧
        ∀ j0 : ℕ, J ≤ j0 →
          ActualGeometry.SourceGeometricData p j0 N M B K c U a b s V)

/- General-family support for `lem:fixed-realization`: the explicit cutoff sum realizes
all endpoint jets and the requested global Hessian bounds. -/
#check (_root_.DFP.Polar.General.Objective.existsSourceObjectiveData :
  ∀ (p : Parameters) (hβ : 0 < p.beta) (hβone : p.beta < 1)
    (ε : ℝ) (hεpos : 0 < ε) (hε : ε < 1),
    ∃ N > 0, ∃ M > 0, ∃ κ > 0, ∃ H ≥ 0, ∃ s > 0, ∃ Ustep > 0, ∃ Cobj ≥ 0,
      ∃ J : ℕ, 0 < J ∧ ∀ j0 : ℕ, J ≤ j0 →
        Objective.SourceObjectiveData p j0 N M κ ε H ∧
          Objective.SourceGeometricData (p.withStartIndex j0) κ s Ustep Cobj)

/- Lemma 10 of `20251124-DFP/MP.zip`: every admissible Wolfe pair
admits the strict stable reference parameters used by the general family. -/
#check (_root_.DFP.Polar.General.strictWolfeBaseExists :
  ∀ {c1 c2 : ℝ} (hc1 : 0 < c1)
    (hc12 : c1 < c2) (hc2 : c2 < 1),
    ∃ ell z : ℝ, StrictWolfeBase c1 c2 ell z)

/-- Lemma 11 of `20251124-DFP/MP.zip`: the general continuation interface
is available for every admissible exponent. -/
theorem lemma11_generalContinuation (p : Parameters) (hβ : 0 < p.beta)
    (hβone : p.beta < 1) :
    ∃ N > 0, ∃ M > 0, ∃ K : ℝ, 0 < K ∧ ∃ J : ℕ, 0 < J ∧ ∀ j0 : ℕ, J ≤ j0 →
      Continuation.TrajectoryBounds p j0 N M ∧
        (∀ j : ℕ,
          Continuation.fastSize p (Continuation.stateAt p j0 j) ≤
              N / ((j0 + j : ℕ) : ℝ) ∧
            |Continuation.slowError p (Continuation.stateAt p j0 j)| ≤
              M * scale p.beta j0 j ^ (1 - p.beta)) ∧
        (∀ k : ℕ, Continuation.RawFeasible (p.withStartIndex j0) k) := by
  obtain ⟨N, hN, M, hM, K, hK, J, hJ, h⟩ :=
    Continuation.existsContinuationEstimates p hβ hβone
  refine ⟨N, hN, M, hM, K, hK, J, hJ, ?_⟩
  intro j0 hj0
  have hdata := h j0 hj0
  refine ⟨hdata.1, ?_, hdata.2.1⟩
  intro j
  exact ⟨hdata.1.fast_bound j, hdata.1.slow_bound j⟩

/- Corollary 12 of `20251124-DFP/MP.zip`: identity initialization in every
finite dimension at least two. -/
#check (_root_.DFP.Polar.General.existsIdentityInitializedCounterexample :
  ∀ (n : ℕ) (hn : 2 ≤ n) (c1 c2 β : ℝ)
    (hc1 : 0 < c1) (hc12 : c1 < c2) (hc2 : c2 < 1) (hβ : β ∈ Set.Ioo 0 1),
    ∃ m > 0, ∃ M ≥ m,
      ∃ result : DFP.WolfeCounterexample.MatrixIdentityLiminfStrongWolfeCertificate n m M c1 c2,
        StrongConvexOn Set.univ m result.iteration.objective ∧
          ∃ i : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
            Transport.EllipseObjectiveProperties β result.iteration i)

/- Lemma 13 of `20251124-DFP/MP.zip`: nonconvergence forces the planar
DFP secant coefficient and the smallest inverse-Hessian eigenvalue to vanish. -/
#check (_root_.DFP.PlanarConvergence.SecantDegeneration.planarDegeneration :
  ∀ (iteration : DFP.SecantIteration 2) {μ c₁ c₂ : ℝ}
    (hf : ContDiff ℝ 2 iteration.objective)
    (hstrong : StrongConvexOn Set.univ μ iteration.objective)
    (hμ : 0 < μ) (hStep : ∀ k, 0 < iteration.stepLength k)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ iteration.objective
      (iteration.point k) (iteration.point (k + 1) - iteration.point k)),
    ∃! xstar : EuclideanSpace ℝ (Fin 2),
      (∀ z, iteration.objective xstar ≤ iteration.objective z) ∧
        (¬ Tendsto iteration.point atTop (𝓝 xstar) →
          DFP.PlanarConvergence.SecantDegeneration.DegenerationEstimates iteration))

end DFPWolfe.MP20251124
