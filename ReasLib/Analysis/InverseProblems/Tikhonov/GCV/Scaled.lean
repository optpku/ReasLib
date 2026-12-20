/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.GCV.MeshProfile
public import ReasLib.Analysis.InverseProblems.Tikhonov.PredictiveRisk.Optimality
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected GCV at the predictive-risk benchmark scale

The mesh induced by positive multiples of the predictive benchmark has explicit
sample-size dependence. Finite quadrature formulas give the scaled objective and
the balance in its derivative.
-/

public section

open scoped BigOperators Matrix Topology
open Filter MeasureTheory

universe u

noncomputable section

namespace TikhonovGcv

variable {Ω : Type u} [MeasurableSpace Ω]
variable (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
variable (K : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
variable (U V : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
variable (s : ∀ n : ℕ, Fin n.succ → ℝ)
variable (R : ∀ n : ℕ, ℝ → Matrix (Fin n.succ) (Fin n.succ) ℝ)
variable (fTrue : ∀ n : ℕ, EuclideanSpace ℝ (Fin n.succ))
variable (η : ∀ n : ℕ, Ω → EuclideanSpace ℝ (Fin n.succ))
variable (b c p q σ : ℝ)

/-- For `p, q > 1`, the exponent `1/p - 1/q` governing the predictive-benchmark
mesh is negative exactly when `q < p`. -/
lemma betaPredScaleMeshExponent_neg_iff
    (h_p : 1 < p) (h_q : 1 < q) :
    1 / p - 1 / q < 0 ↔ q < p := by
  have hp_pos : 0 < p := by
    linarith
  have hq_pos : 0 < q := by
    linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hpq_pos : 0 < p * q := mul_pos hp_pos hq_pos
  have hrewrite : 1 / p - 1 / q = (q - p) / (p * q) := by
    field_simp [hp_ne, hq_ne]
  rw [hrewrite]
  constructor
  · intro hneg
    by_contra hqp
    have hnonneg : 0 ≤ (q - p) / (p * q) := by
      refine div_nonneg ?_ hpq_pos.le
      exact sub_nonneg.mpr (le_of_not_gt hqp)
    linarith
  · intro hqp
    exact div_neg_of_neg_of_pos (sub_neg.mpr hqp) hpq_pos

/-- The exponent governing `(n.succ : ℝ) * h_n` on
the `β_pred` scale is always positive under the standing positivity
assumptions. -/
lemma betaPredScaleMeshMulExponent_pos
    (h_p : 1 < p) (h_q : 1 < q) :
    0 < 1 + (1 / p - 1 / q) := by
  have hp_inv_pos : 0 < 1 / p := by
    positivity
  have hq_inv_lt_one : 1 / q < 1 := by
    have hq_pos : 0 < q := by
      linarith
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    field_simp [hq_ne]
    linarith
  linarith

omit [MeasureTheory.IsProbabilityMeasure μ] in
/-- A positive minimizing family for the expected GCV
objective has zero derivative at each minimizer. -/
lemma expectedObjectiveDeriv_zero_of_optimalFamily
    {alphaV : ℕ → ℝ}
    (h_alphaV_pos : ∀ n, alphaV n ∈ Set.Ioi (0 : ℝ))
    (h_alphaV :
      ParameterChoice.IsOptimalParameterFamily
        (expectedObjective μ K R fTrue η)
        (fun _ ↦ Set.Ioi (0 : ℝ))
        alphaV) :
    ∀ n, deriv (expectedObjective μ K R fTrue η n) (alphaV n) = 0 := by
  have h_alphaV_min :=
    (ParameterChoice.isOptimalParameterFamily_iff
      (expectedObjective μ K R fTrue η)
      (fun _ ↦ Set.Ioi (0 : ℝ))
      alphaV).1 h_alphaV
  intro n
  have h_localMinOn :
      IsLocalMinOn
        (expectedObjective μ K R fTrue η n)
        (Set.Ioi (0 : ℝ))
        (alphaV n) := by
    -- Localize the global minimizer on the admissible positive half-line.
    exact (h_alphaV_min n).isLocalMinOn
  have h_localMin :
      IsLocalMin (expectedObjective μ K R fTrue η n) (alphaV n) := by
    -- The positivity hypothesis places the minimizer in the interior of `Ioi 0`.
    exact h_localMinOn.isLocalMin (isOpen_Ioi.mem_nhds (h_alphaV_pos n))
  -- Fermat's theorem turns the interior local minimizer into the vanishing derivative.
  exact h_localMin.deriv_eq_zero

/-- Specializing the exact mode-profile quotient to
the `t * β_pred` scale only substitutes the scaled parameter into the existing
finite-sum formula. -/
lemma expectedObjective_atScaledBeta_eq_modeProfileQuotient
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (h_white :
      ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd :
      ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov :
      ∀ n α,
        HasReconstructionSpectralRep
          (R n α)
          (U n)
          (V n)
          (SpectralFilter.discreteTikhonov n.succ α)
          (s n))
    (h_singularValueSquareDecay :
      ∀ n (i : Fin n.succ),
        s n i ^ 2 = c * ((i.1.succ : ℕ) : ℝ) ^ (-p))
    (h_fourierCoefficientSquareDecay :
      ∀ n (i : Fin n.succ),
        (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 =
          b * ((i.1.succ : ℕ) : ℝ) ^ (-q))
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    expectedObjective μ K R fTrue η n
        (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ) =
      ((1 / (n.succ : ℝ)) *
          ∑ k ∈ Finset.range n.succ,
            (b *
                (((n.succ : ℝ) *
                    (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) ^ 2) /
              c) *
              (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
                (1 +
                    (((n.succ : ℝ) *
                          (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) /
                        c) *
                      (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2 +
        (σ ^ 2 / (n.succ : ℝ)) *
          ∑ k ∈ Finset.range n.succ,
            (((((n.succ : ℝ) *
                    (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) /
                  c) ^ 2) *
                (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
              (1 +
                  (((n.succ : ℝ) *
                        (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) /
                      c) *
                    (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2) /
        ((1 -
          (1 /
              (((n.succ : ℝ) *
                    ((((n.succ : ℝ) *
                            (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) /
                          c) ^
                        (1 / p)))) *
            KernelMoment.quadratureSum p 1 0 n.succ
              ((((n.succ : ℝ) *
                        (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) /
                      c) ^
                    (1 / p)))) ^ 2) := by
  -- Specialize the already-proved exact quotient formula to the scaled
  -- parameter `α = t * β_pred`.
  exact
    expectedObjective_eq_modeProfileQuotient
      (μ := μ) (K := K) (U := U) (V := V) (s := s) (R := R)
      (fTrue := fTrue) (η := η) (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_c h_p
      (α := t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)
      (TikhonovPredictiveRisk.scaledBetaPred_pos
        (b := b) (c := c) (p := p) (q := q) (σ := σ)
        h_b h_c h_p h_q h_σ h_nonsaturated h_t n)
      h_white h_svd h_tikhonov h_singularValueSquareDecay
      h_fourierCoefficientSquareDecay

/-- The scaled mesh parameter attached to the
normalized family `α = t * β_pred(n.succ)`. -/
abbrev scaledMesh
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((((n.succ : ℝ) * (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) / c) ^
    (1 / p))

/-- The exact denominator defect in the scaled
mode-profile quotient. -/
abbrev scaledExpectedObjectiveDefect
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  1 -
    (1 / (((n.succ : ℝ) * scaledMesh b c p q σ n t))) *
      KernelMoment.quadratureSum p 1 0 n.succ
        (scaledMesh b c p q σ n t)

/-- The bias-side numerator in the exact scaled
mode-profile quotient. -/
abbrev scaledExpectedObjectiveBias
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / (n.succ : ℝ)) *
    ∑ k ∈ Finset.range n.succ,
      (b * (((n.succ : ℝ) *
          (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) ^ 2) / c) *
        (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
          (1 +
              (((n.succ : ℝ) *
                    (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) /
                  c) *
                (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2

/-- The variance-side numerator in the exact scaled
mode-profile quotient. -/
abbrev scaledExpectedObjectiveVariance
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (σ ^ 2 / (n.succ : ℝ)) *
    ∑ k ∈ Finset.range n.succ,
      (((((n.succ : ℝ) *
              (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) /
            c) ^ 2) *
          (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
        (1 +
            (((n.succ : ℝ) *
                  (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) /
                c) *
              (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2

/-- The exact scaled mode-profile quotient obtained
after substituting `α = t * β_pred(n.succ)`. -/
abbrev scaledExpectedObjectiveQuotient
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (scaledExpectedObjectiveBias b c p q σ n t +
      scaledExpectedObjectiveVariance b c p q σ n t) /
    (scaledExpectedObjectiveDefect b c p q σ n t) ^ 2

/-- The scaled mesh stays strictly positive on the
positive `β_pred` scale. -/
lemma scaledMesh_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    0 < scaledMesh b c p q σ n t := by
  -- Expand the mesh and use positivity of the scaled benchmark parameter.
  dsimp [scaledMesh]
  positivity [TikhonovPredictiveRisk.scaledBetaPred_pos
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_t n]

/-- Raising the scaled mesh back to the power `p`
recovers the exact finite-dimensional Tikhonov scale `((n * α) / c)`. -/
lemma scaledMesh_rpow_p_eq
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    (scaledMesh b c p q σ n t) ^ p =
      ((n.succ : ℝ) *
          (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) / c := by
  let scale : ℝ :=
    ((n.succ : ℝ) * (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) / c
  have hscale_pos : 0 < scale := by
    -- The scaled finite-dimensional Tikhonov parameter is positive.
    dsimp [scale]
    have hb := TikhonovPredictiveRisk.betaPred_pos
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated ⟨n.succ, Nat.succ_pos n⟩
    exact div_pos (mul_pos (by positivity) (mul_pos h_t hb)) h_c
  have hp_ne : p ≠ 0 := by
    linarith
  -- Expand the mesh definition and cancel the reciprocal exponent `1 / p`.
  calc
    (scaledMesh b c p q σ n t) ^ p = (scale ^ (1 / p)) ^ p := by
      rfl
    _ = scale ^ ((1 / p) * p) := by
      rw [Real.rpow_mul hscale_pos.le]
    _ = scale ^ (1 : ℝ) := by
      congr 1
      field_simp [hp_ne]
    _ = scale := by
      rw [Real.rpow_one]

/-- The exact scaled denominator defect is already
the mesh-profile defect evaluated at `h = scaledMesh`. -/
lemma scaledExpectedObjectiveDefect_eq_meshProfileDefect
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) :
    scaledExpectedObjectiveDefect b c p q σ n t =
      meshProfileDefect p n (scaledMesh b c p q σ n t) := by
  -- The denominator defect depends on `t` only through the mesh parameter.
  rfl

/-- The exact scaled bias numerator can be rewritten
as a mesh-only profile evaluated at `h = scaledMesh`. -/
lemma scaledExpectedObjectiveBias_eq_meshProfileBias
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    scaledExpectedObjectiveBias b c p q σ n t =
      meshProfileBias b c p q n (scaledMesh b c p q σ n t) := by
  let β := TikhonovPredictiveRisk.betaPred b c p q σ n.succ
  let scale : ℝ := ((n.succ : ℝ) * (t * β)) / c
  have hmesh_pos :
      0 < scaledMesh b c p q σ n t :=
    scaledMesh_pos
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  have hmesh_p :
      (scaledMesh b c p q σ n t) ^ p = scale := by
    -- Replace the mesh power by the exact Tikhonov scale before comparing terms.
    simpa [β, scale] using
      scaledMesh_rpow_p_eq
        (b := b) (c := c) (p := p) (q := q) (σ := σ)
        h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  have hmesh_two_p :
      (scaledMesh b c p q σ n t) ^ (2 * p) = scale ^ 2 := by
    -- The `2p`-power is just the square of the recovered scale.
    calc
      (scaledMesh b c p q σ n t) ^ (2 * p)
          = (scaledMesh b c p q σ n t) ^ (p + p) := by
              congr 1
              ring
      _ =
          (scaledMesh b c p q σ n t) ^ p *
            (scaledMesh b c p q σ n t) ^ p := by
              rw [Real.rpow_add hmesh_pos]
      _ = scale * scale := by rw [hmesh_p]
      _ = scale ^ 2 := by ring
  have hcoeff :
      (b * (((n.succ : ℝ) * (t * β)) ^ 2) / c) =
        b * c * scale ^ 2 := by
    -- Match the old coefficient with the mesh-only coefficient through `scale = (nα)/c`.
    dsimp [scale]
    field_simp [h_c.ne']
  -- Rewrite the full numerator term-by-term in the mesh variable.
  rw [scaledExpectedObjectiveBias, meshProfileBias]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [hmesh_p, hmesh_two_p, hcoeff]

/-- The exact scaled variance numerator can be
rewritten as a mesh-only profile evaluated at `h = scaledMesh`. -/
lemma scaledExpectedObjectiveVariance_eq_meshProfileVariance
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    scaledExpectedObjectiveVariance b c p q σ n t =
      meshProfileVariance p σ n (scaledMesh b c p q σ n t) := by
  let β := TikhonovPredictiveRisk.betaPred b c p q σ n.succ
  let scale : ℝ := ((n.succ : ℝ) * (t * β)) / c
  have hmesh_pos :
      0 < scaledMesh b c p q σ n t :=
    scaledMesh_pos
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  have hmesh_p :
      (scaledMesh b c p q σ n t) ^ p = scale := by
    -- Replace the mesh power by the exact Tikhonov scale before comparing terms.
    simpa [β, scale] using
      scaledMesh_rpow_p_eq
        (b := b) (c := c) (p := p) (q := q) (σ := σ)
        h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  have hmesh_two_p :
      (scaledMesh b c p q σ n t) ^ (2 * p) = scale ^ 2 := by
    -- The `2p`-power is the square of the same recovered scale.
    calc
      (scaledMesh b c p q σ n t) ^ (2 * p)
          = (scaledMesh b c p q σ n t) ^ (p + p) := by
              congr 1
              ring
      _ =
          (scaledMesh b c p q σ n t) ^ p *
            (scaledMesh b c p q σ n t) ^ p := by
              rw [Real.rpow_add hmesh_pos]
      _ = scale * scale := by rw [hmesh_p]
      _ = scale ^ 2 := by ring
  -- Rewrite the full numerator term-by-term in the mesh variable.
  rw [scaledExpectedObjectiveVariance, meshProfileVariance]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [hmesh_p, hmesh_two_p]

/-- The exact scaled expected-GCV quotient can be
rewritten as a mesh-only quotient evaluated at `h = scaledMesh`. -/
lemma scaledExpectedObjectiveQuotient_eq_meshProfileQuotient
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    scaledExpectedObjectiveQuotient b c p q σ n t =
      meshProfileQuotient b c p q σ n (scaledMesh b c p q σ n t) := by
  -- Route correction: move the exact scaled quotient into one stable spelling
  -- world before differentiating or analyzing signs.
  rw [scaledExpectedObjectiveQuotient, meshProfileQuotient]
  rw [scaledExpectedObjectiveBias_eq_meshProfileBias
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_t n]
  rw [scaledExpectedObjectiveVariance_eq_meshProfileVariance
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_t n]

/-- The positive benchmark-scale mesh is an explicit constant times
`(n+1) ^ (1/p - 1/q)` under the nonsaturated predictive-risk hypotheses. -/
lemma scaledMesh_eq_constant_mul_power
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    scaledMesh b c p q σ n t =
      ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
          (σ ^ 2) ^ (p / q)) ^ (1 / p)) *
        (n.succ : ℝ) ^ (1 / p - 1 / q) := by
  have hp_pos : 0 < p := by
    linarith
  have hq_pos : 0 < q := by
    linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hq1_pos : 0 < q - 1 := by
    linarith
  have h_betaConst_pos : 0 < TikhonovPredictiveRisk.betaPredConstant b c p q := by
    -- Expand the predictive benchmark constant and check the coefficient ratio
    -- is positive before taking the real power.
    rw [TikhonovPredictiveRisk.betaPredConstant_def]
    have h_ratio_pos :
        0 <
          TikhonovPredictiveRisk.predictiveRiskC2 c p /
            ((q - 1) * TikhonovPredictiveRisk.predictiveRiskC1 b c p q) := by
      exact
        div_pos
          (TikhonovPredictiveRisk.predictiveRiskC2_pos c p h_c h_p)
          (mul_pos hq1_pos
            (TikhonovPredictiveRisk.predictiveRiskC1_pos b c p q h_b h_c h_p h_q h_nonsaturated))
    exact Real.rpow_pos_of_pos h_ratio_pos _
  have h_sigma_sq_pos : 0 < σ ^ 2 := by
    nlinarith [sq_pos_of_pos h_σ]
  have hn_pos : 0 < (n.succ : ℝ) := by
    positivity
  have h_n_factor :
      (n.succ : ℝ) * (((σ ^ 2) / (n.succ : ℝ)) ^ (p / q)) =
        (σ ^ 2) ^ (p / q) * (n.succ : ℝ) ^ (1 - p / q) := by
    have h_div_rpow :
        (((σ ^ 2) / (n.succ : ℝ)) ^ (p / q)) =
          (σ ^ 2) ^ (p / q) / (n.succ : ℝ) ^ (p / q) := by
      rw [Real.div_rpow (show 0 ≤ σ ^ 2 by positivity) hn_pos.le]
    calc
      (n.succ : ℝ) * (((σ ^ 2) / (n.succ : ℝ)) ^ (p / q))
          = (n.succ : ℝ) * ((σ ^ 2) ^ (p / q) / (n.succ : ℝ) ^ (p / q)) := by
              rw [h_div_rpow]
      _ = (σ ^ 2) ^ (p / q) * ((n.succ : ℝ) / (n.succ : ℝ) ^ (p / q)) := by
            ring
      _ = (σ ^ 2) ^ (p / q) * (n.succ : ℝ) ^ (1 - p / q) := by
            congr 1
            calc
              (n.succ : ℝ) / (n.succ : ℝ) ^ (p / q)
                  = (n.succ : ℝ) ^ (1 : ℝ) / (n.succ : ℝ) ^ (p / q) := by
                      rw [Real.rpow_one]
              _ = (n.succ : ℝ) ^ (1 + -(p / q)) := by
                    rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
              _ = (n.succ : ℝ) ^ (1 - p / q) := by
                    simp [sub_eq_add_neg]
  have h_scale :
      ((n.succ : ℝ) * (t * TikhonovPredictiveRisk.betaPredConstant b c p q *
          (((σ ^ 2) / (n.succ : ℝ)) ^ (p / q))) / c) =
        ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
            (σ ^ 2) ^ (p / q)) *
          (n.succ : ℝ) ^ (1 - p / q)) := by
    -- Separate the `n`-dependent factor from the benchmark constant, then use
    -- the exact `n * ((σ² / n) ^ (p / q))` power law.
    have h_split :
        ((n.succ : ℝ) * (t * TikhonovPredictiveRisk.betaPredConstant b c p q *
            (((σ ^ 2) / (n.succ : ℝ)) ^ (p / q))) / c) =
          (((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
            ((n.succ : ℝ) * (((σ ^ 2) / (n.succ : ℝ)) ^ (p / q)))) := by
      field_simp [h_c.ne']
    calc
      ((n.succ : ℝ) * (t * TikhonovPredictiveRisk.betaPredConstant b c p q *
          (((σ ^ 2) / (n.succ : ℝ)) ^ (p / q))) / c)
          =
        (((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
          ((n.succ : ℝ) * (((σ ^ 2) / (n.succ : ℝ)) ^ (p / q)))) := h_split
      _ =
        (((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
          ((σ ^ 2) ^ (p / q) * (n.succ : ℝ) ^ (1 - p / q))) := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              congrArg
                (fun x ↦
                  ((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) * x)
                h_n_factor
      _ =
        ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
            (σ ^ 2) ^ (p / q)) *
          (n.succ : ℝ) ^ (1 - p / q)) := by
            ring
  have h_const_nonneg :
      0 ≤
        (((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
          (σ ^ 2) ^ (p / q)) := by
    positivity
  have h_beta_expand :
      ((n.succ : ℝ) * (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ) / c) =
        ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
            (σ ^ 2) ^ (p / q)) *
          (n.succ : ℝ) ^ (1 - p / q)) := by
    -- Rewrite `β_pred` to its explicit closed form before reusing the scale
    -- normalization from `h_scale`.
    rw [TikhonovPredictiveRisk.betaPred_def]
    simpa [mul_assoc] using h_scale
  -- Normalize the predictive benchmark scale, then split the final real power
  -- into its constant factor and its `n`-power.
  calc
    (((((n.succ : ℝ) * (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) / c) ^
        (1 / p)))
        =
      (((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
          (σ ^ 2) ^ (p / q)) *
        (n.succ : ℝ) ^ (1 - p / q)) ^ (1 / p)) := by
          rw [h_beta_expand]
    _ =
      ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
          (σ ^ 2) ^ (p / q)) ^ (1 / p)) *
        (((n.succ : ℝ) ^ (1 - p / q)) ^ (1 / p)) := by
          rw [Real.mul_rpow h_const_nonneg (show 0 ≤ (n.succ : ℝ) ^ (1 - p / q) by positivity)]
    _ =
      ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
          (σ ^ 2) ^ (p / q)) ^ (1 / p)) *
        (n.succ : ℝ) ^ ((1 - p / q) * (1 / p)) := by
          rw [Real.rpow_mul hn_pos.le]
    _ =
      ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
          (σ ^ 2) ^ (p / q)) ^ (1 / p)) *
        (n.succ : ℝ) ^ (1 / p - 1 / q) := by
          congr 2
          field_simp [hp_ne, hq_ne]

/-- Differentiating the scaled mesh contributes the
simple prefactor `h_n(t) / (p * t)`. -/
lemma scaledMesh_hasDerivAt
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    HasDerivAt (fun u : ℝ ↦ scaledMesh b c p q σ n u)
      (scaledMesh b c p q σ n t / (p * t)) t := by
  let β := TikhonovPredictiveRisk.betaPred b c p q σ n.succ
  let A : ℝ := ((n.succ : ℝ) * β) / c
  have hβ_pos : 0 < β := by
    -- The predictive benchmark stays positive at every shifted data size.
    dsimp [β]
    exact
      TikhonovPredictiveRisk.betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated
        ⟨n.succ, Nat.succ_pos n⟩
  have hA_pos : 0 < A := by
    -- The affine scale inside the mesh is positive as well.
    dsimp [A]
    positivity
  have hp_ne : p ≠ 0 := by
    linarith
  have ht_ne : t ≠ 0 := h_t.ne'
  have hAt_pos : 0 < A * t := mul_pos hA_pos h_t
  have hlin : HasDerivAt (fun u : ℝ ↦ A * u) A t := by
    -- The inner scaling map is affine-linear.
    simpa [A] using (hasDerivAt_const_mul (x := t) A)
  have hrpow :
      HasDerivAt (fun u : ℝ ↦ (A * u) ^ (1 / p))
        (A * (1 / p) * (A * t) ^ (1 / p - 1)) t := by
    -- Differentiate the positive real power once the affine scale is explicit.
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hlin.rpow_const (p := 1 / p) (Or.inl (mul_ne_zero hA_pos.ne' ht_ne))
  have hderiv :
      A * (1 / p) * (A * t) ^ (1 / p - 1) =
        scaledMesh b c p q σ n t / (p * t) := by
    -- Rewrite the derivative into the normalized mesh form used later by the
    -- quotient-rule interface.
    have hpow :
        (A * t) * (A * t) ^ (1 / p - 1) = (A * t) ^ (1 / p) := by
      calc
        (A * t) * (A * t) ^ (1 / p - 1)
            = (A * t) ^ (1 : ℝ) * (A * t) ^ (1 / p - 1) := by
                rw [Real.rpow_one]
        _ = (A * t) ^ (1 + (1 / p - 1)) := by
              rw [← Real.rpow_add hAt_pos]
        _ = (A * t) ^ (1 / p) := by
              congr 1
              ring
    calc
      A * (1 / p) * (A * t) ^ (1 / p - 1)
          = (1 / (p * t)) * ((A * t) * (A * t) ^ (1 / p - 1)) := by
              field_simp [hp_ne, ht_ne]
      _ = (1 / (p * t)) * (A * t) ^ (1 / p) := by
            rw [hpow]
      _ = scaledMesh b c p q σ n t / (p * t) := by
            simp [scaledMesh, A, β, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  -- Convert the affine-power derivative back to the local mesh notation.
  convert hrpow using 1
  · ext u
    dsimp [scaledMesh, A, β]
    congr 1
    ring
  · exact hderiv.symm

/-- The exact scaled quotient can now be referred to
through named numerator and defect pieces instead of the raw substituted term. -/
lemma expectedObjective_atScaledBeta_eq_scaledQuotient
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (h_white :
      ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd :
      ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov :
      ∀ n α,
        HasReconstructionSpectralRep
          (R n α)
          (U n)
          (V n)
          (SpectralFilter.discreteTikhonov n.succ α)
          (s n))
    (h_singularValueSquareDecay :
      ∀ n (i : Fin n.succ),
        s n i ^ 2 = c * ((i.1.succ : ℕ) : ℝ) ^ (-p))
    (h_fourierCoefficientSquareDecay :
      ∀ n (i : Fin n.succ),
        (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 =
          b * ((i.1.succ : ℕ) : ℝ) ^ (-q))
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    expectedObjective μ K R fTrue η n
        (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ) =
      scaledExpectedObjectiveQuotient b c p q σ n t := by
  -- Route correction: freeze the exact substituted quotient behind named
  -- pieces before attempting any derivative or sign analysis.
  simpa [scaledExpectedObjectiveQuotient, scaledExpectedObjectiveBias,
    scaledExpectedObjectiveVariance, scaledExpectedObjectiveDefect, scaledMesh] using
    expectedObjective_atScaledBeta_eq_modeProfileQuotient
      (μ := μ) (K := K) (U := U) (V := V) (s := s) (R := R)
      (fTrue := fTrue) (η := η) (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated
      h_white h_svd h_tikhonov h_singularValueSquareDecay
      h_fourierCoefficientSquareDecay h_t n

/-- The normalized trace defect at a positive multiple of the predictive benchmark
is strictly positive under the positive nonsaturated hypotheses. -/
lemma scaledExpectedObjectiveDefect_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    0 < scaledExpectedObjectiveDefect b c p q σ n t := by
  let h : ℝ :=
    ((((n.succ : ℝ) * (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) / c) ^
      (1 / p))
  let term : Fin n.succ → ℝ := fun i ↦
    ((h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) /
      (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p)
  have h_hpos : 0 < h := by
    -- The scaled mesh inherits positivity from the positive scaled parameter.
    dsimp [h]
    positivity [TikhonovPredictiveRisk.scaledBetaPred_pos
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n]
  have h_average :
      (1 / (n.succ : ℝ)) * ∑ i : Fin n.succ, term i =
        1 - (1 / (((n.succ : ℝ) * h))) * KernelMoment.quadratureSum p 1 0 n.succ h := by
    -- Rewrite the defect as the averaged positive complement profile.
    simpa [term] using
      (averageComplement_eq_one_sub_kernelMoment (n := n) (p := p) (h := h) h_hpos)
  have hterm_zero_pos : 0 < term 0 := by
    -- The first complement term is already strictly positive.
    dsimp [term]
    positivity
  have hsum_ge : term 0 ≤ ∑ i : Fin n.succ, term i := by
    -- The positive first term is bounded by the whole finite sum.
    exact
      Finset.single_le_sum
        (fun i hi ↦ by
          show 0 ≤ term i
          dsimp [term]
          positivity)
        (by simp : (0 : Fin n.succ) ∈ (Finset.univ : Finset (Fin n.succ)))
  have hsum_pos : 0 < ∑ i : Fin n.succ, term i := by
    -- A finite sum of nonnegative terms is positive once one explicit term is.
    exact lt_of_lt_of_le hterm_zero_pos hsum_ge
  have h_average_pos :
      0 < (1 / (n.succ : ℝ)) * ∑ i : Fin n.succ, term i := by
    -- The averaging factor over `Fin n.succ` is also positive.
    exact mul_pos (by positivity) hsum_pos
  have htarget :
      0 < 1 - (1 / (((n.succ : ℝ) * h))) * KernelMoment.quadratureSum p 1 0 n.succ h := by
    -- Replace the defect by the positive averaged complement expression.
    rw [← h_average]
    exact h_average_pos
  simpa only [scaledExpectedObjectiveDefect, scaledMesh, h] using htarget

/-- Near any positive normalized scale `t`, the
expected GCV family on the `t * β_pred` scale agrees with the mesh-profile
quotient composed with `scaledMesh`. -/
lemma scaledExpectedObjective_eventuallyEq_meshProfileComposite
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (h_white :
      ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd :
      ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov :
      ∀ n α,
        HasReconstructionSpectralRep
          (R n α)
          (U n)
          (V n)
          (SpectralFilter.discreteTikhonov n.succ α)
          (s n))
    (h_singularValueSquareDecay :
      ∀ n (i : Fin n.succ),
        s n i ^ 2 = c * ((i.1.succ : ℕ) : ℝ) ^ (-p))
    (h_fourierCoefficientSquareDecay :
      ∀ n (i : Fin n.succ),
        (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 =
          b * ((i.1.succ : ℕ) : ℝ) ^ (-q))
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    (fun u : ℝ ↦
        expectedObjective μ K R fTrue η n
          (u * TikhonovPredictiveRisk.betaPred b c p q σ n.succ)) =ᶠ[nhds t]
      (fun u : ℝ ↦
        meshProfileQuotient b c p q σ n (scaledMesh b c p q σ n u)) := by
  have h_positive : Set.Ioi (0 : ℝ) ∈ nhds t := isOpen_Ioi.mem_nhds h_t
  -- On the positive half-line, both spellings are exactly the same quotient.
  filter_upwards [h_positive] with u hu
  rw [expectedObjective_atScaledBeta_eq_scaledQuotient
    (μ := μ) (K := K) (U := U) (V := V) (s := s) (R := R)
    (fTrue := fTrue) (η := η) (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated
    h_white h_svd h_tikhonov h_singularValueSquareDecay
    h_fourierCoefficientSquareDecay hu n]
  rw [scaledExpectedObjectiveQuotient_eq_meshProfileQuotient
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated hu n]

/-- The derivative on the normalized `t * β_pred`
scale may be computed in the mesh-profile spelling because the two families
agree on a neighborhood of every positive `t`. -/
lemma scaledExpectedObjective_deriv_eq_meshProfileCompositeDeriv
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (h_white :
      ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd :
      ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov :
      ∀ n α,
        HasReconstructionSpectralRep
          (R n α)
          (U n)
          (V n)
          (SpectralFilter.discreteTikhonov n.succ α)
          (s n))
    (h_singularValueSquareDecay :
      ∀ n (i : Fin n.succ),
        s n i ^ 2 = c * ((i.1.succ : ℕ) : ℝ) ^ (-p))
    (h_fourierCoefficientSquareDecay :
      ∀ n (i : Fin n.succ),
        (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 =
          b * ((i.1.succ : ℕ) : ℝ) ^ (-q))
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    deriv
        (fun u : ℝ ↦
          expectedObjective μ K R fTrue η n
            (u * TikhonovPredictiveRisk.betaPred b c p q σ n.succ))
        t =
      deriv
        (fun u : ℝ ↦
          meshProfileQuotient b c p q σ n (scaledMesh b c p q σ n u))
        t := by
  -- Replace the scaled expected objective by the equal mesh-profile composite
  -- in a neighborhood of the positive point `t`.
  exact Filter.EventuallyEq.deriv_eq
    (scaledExpectedObjective_eventuallyEq_meshProfileComposite
      (μ := μ) (K := K) (U := U) (V := V) (s := s) (R := R)
      (fTrue := fTrue) (η := η) (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated
      h_white h_svd h_tikhonov h_singularValueSquareDecay
      h_fourierCoefficientSquareDecay h_t n)

/-- A lower bound on `dist t 1` forces `t` to lie on
one side of the gap around `1`. -/
lemma le_one_sub_or_one_add_le_of_le_dist
    {ε t : ℝ} (h_dist : ε ≤ dist t 1) :
    t ≤ 1 - ε ∨ 1 + ε ≤ t := by
  -- Rewrite the distance to `1` as an absolute value and split by the sign of
  -- `t - 1`.
  rw [Real.dist_eq, abs_sub_comm] at h_dist
  by_cases h_le : t ≤ 1
  · left
    have h_abs : |1 - t| = 1 - t := abs_of_nonneg (sub_nonneg.mpr h_le)
    rw [h_abs] at h_dist
    linarith
  · right
    have h_lt : 1 < t := lt_of_not_ge h_le
    have h_abs : |1 - t| = t - 1 := by
      rw [abs_of_neg (sub_neg.mpr h_lt)]
      ring
    rw [h_abs] at h_dist
    linarith

/-- The chain-rule prefactor contributed by
`scaledMesh` is strictly positive on the positive benchmark scale. -/
lemma scaledMesh_hasDerivAt_factor_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    0 < scaledMesh b c p q σ n t / (p * t) := by
  -- Both the mesh and the denominator factors are positive under the standing
  -- admissibility assumptions.
  have h_mesh_pos :=
    scaledMesh_pos
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  have h_p_pos : 0 < p := by
    linarith
  positivity

/-- After composing with `scaledMesh`, all positive
chain-rule and denominator terms can be isolated from the remaining balance. -/
abbrev scaledExpectedObjectivePositiveFactor
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (scaledMesh b c p q σ n t / (p * t)) /
    (meshProfileDefect p n (scaledMesh b c p q σ n t)) ^ 3

/-- After the positive factor is extracted, the
remaining sign problem is the explicit mesh-profile quotient balance evaluated
at `scaledMesh`. -/
abbrev scaledExpectedObjectiveBalance
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  meshProfileQuotientBalance b c p q σ n (scaledMesh b c p q σ n t)

/-- The factor isolated from the scaled derivative is
strictly positive on the positive benchmark scale. -/
lemma scaledExpectedObjectivePositiveFactor_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    0 < scaledExpectedObjectivePositiveFactor b c p q σ n t := by
  have h_mesh_pos :=
    scaledMesh_pos
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  have h_factor_pos :=
    scaledMesh_hasDerivAt_factor_pos
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  have h_defect_pos :
      0 < meshProfileDefect p n (scaledMesh b c p q σ n t) :=
    meshProfileDefect_pos (p := p) (n := n) h_mesh_pos
  -- Every factor in the isolated prefactor is positive, so only the balance
  -- can affect the derivative sign.
  dsimp [scaledExpectedObjectivePositiveFactor]
  positivity

/-- Differentiating the scaled mesh-profile quotient
splits into one positive prefactor times the explicit balance term. -/
lemma scaledExpectedObjectiveDeriv_eq_positiveFactor_mulBalance
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    deriv
        (fun u : ℝ ↦ meshProfileQuotient b c p q σ n (scaledMesh b c p q σ n u))
        t =
      scaledExpectedObjectivePositiveFactor b c p q σ n t *
        scaledExpectedObjectiveBalance b c p q σ n t := by
  let hmesh := scaledMesh b c p q σ n t
  have h_mesh_pos :=
    scaledMesh_pos
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  have h_comp :
      HasDerivAt
        (fun u : ℝ ↦ meshProfileQuotient b c p q σ n (scaledMesh b c p q σ n u))
        ((meshProfileQuotientBalance b c p q σ n hmesh /
              (meshProfileDefect p n hmesh) ^ 3) *
          (hmesh / (p * t)))
        t := by
    -- Compose the mesh-profile quotient derivative with the explicit
    -- derivative of `scaledMesh`.
    exact
      (meshProfileQuotient_hasDerivAt_pos
        (b := b) (c := c) (p := p) (q := q) (σ := σ) (n := n)
        (by simpa [hmesh] using h_mesh_pos)).comp t
        (scaledMesh_hasDerivAt
          (b := b) (c := c) (p := p) (q := q) (σ := σ)
          h_b h_c h_p h_q h_σ h_nonsaturated h_t n)
  -- Factor the composite derivative into the positive factor and mesh balance.
  calc
    deriv
        (fun u : ℝ ↦ meshProfileQuotient b c p q σ n (scaledMesh b c p q σ n u))
        t =
      (meshProfileQuotientBalance b c p q σ n hmesh / (meshProfileDefect p n hmesh) ^ 3) *
        (hmesh / (p * t)) := by
          simpa [hmesh] using h_comp.deriv
    _ =
      scaledExpectedObjectivePositiveFactor b c p q σ n t *
        scaledExpectedObjectiveBalance b c p q σ n t := by
          dsimp [scaledExpectedObjectivePositiveFactor, scaledExpectedObjectiveBalance, hmesh]
          ring

/-- Evaluating the remaining balance term at the
scaled mesh rewrites the bias and variance pieces into the same finite kernel quadratures. -/
lemma scaledExpectedObjectiveBalance_eq_quadratureBalance
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    let h := scaledMesh b c p q σ n t
    scaledExpectedObjectiveBalance b c p q σ n t =
      ((((2 * p * b * c / (n.succ : ℝ)) * h ^ (p + q - 2) *
            KernelMoment.quadratureSum p 3 (p - q) n.succ h) +
          ((2 * p * σ ^ 2 / ((n.succ : ℝ) * h ^ 2)) *
            KernelMoment.quadratureSum p 3 (2 * p) n.succ h)) *
        meshProfileDefect p n h) -
      (2 : ℝ) *
        (((b * c * h ^ (p + q - 1) / (n.succ : ℝ)) *
            KernelMoment.quadratureSum p 2 (p - q) n.succ h) +
          ((σ ^ 2 / ((n.succ : ℝ) * h)) *
            KernelMoment.quadratureSum p 2 (2 * p) n.succ h)) *
        ((p / ((n.succ : ℝ) * h ^ 2)) *
          KernelMoment.quadratureSum p 2 p n.succ h) := by
  let h := scaledMesh b c p q σ n t
  have h_pos : 0 < h := by
    -- The scaled mesh stays positive, so the quadrature-profile rewrites apply
    -- without reopening the denominator side conditions.
    simpa [h] using
      scaledMesh_pos
        (b := b) (c := c) (p := p) (q := q) (σ := σ)
        h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  -- Rewrite the bias and variance pieces once so every regime starts from the
  -- same quadrature-balance spelling.
  dsimp [scaledExpectedObjectiveBalance, h, meshProfileQuotientBalance]
  rw [meshProfileBias_eq_quadratureSum (b := b) (c := c) (p := p) (q := q) (n := n) h_pos]
  rw [meshProfileVariance_eq_quadratureSum (p := p) (σ := σ) (n := n) h_pos]
  simp [h]

/-- In the small-mesh regime `q < p`, the normalized
mesh on the `t * β_pred` scale tends to `0` through positive values. -/
lemma scaledMesh_tendsto_zero_of_q_lt_p
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (h_qp : q < p) {t : ℝ} (h_t : 0 < t) :
    Filter.Tendsto (fun n : ℕ ↦ scaledMesh b c p q σ n t) Filter.atTop
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  let a : ℝ := 1 / p - 1 / q
  let pref : ℝ :=
    ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
        (σ ^ 2) ^ (p / q)) ^ (1 / p))
  have h_succ_tendsto_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n.succ : ℝ)) Filter.atTop Filter.atTop := by
    simpa [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have h_a_neg : a < 0 := by
    -- The sign of the mesh exponent is exactly the sign of `q - p`.
    simpa [a] using (betaPredScaleMeshExponent_neg_iff (p := p) (q := q) h_p h_q).2 h_qp
  have h_power_zero :
      Filter.Tendsto (fun n : ℕ ↦ (n.succ : ℝ) ^ a) Filter.atTop (nhds 0) := by
    let y : ℝ := -a
    have h_neg_a_pos : 0 < y := by
      linarith
    -- The `n`-power decays because the exponent is negative in the regime `q < p`.
    have hyexp : -y = a := by
      dsimp [y]
      ring
    simpa [Function.comp_def, hyexp] using
      ((tendsto_rpow_neg_atTop h_neg_a_pos).comp h_succ_tendsto_atTop)
  have h_limit_zero :
      Filter.Tendsto (fun n : ℕ ↦ pref * (n.succ : ℝ) ^ a) Filter.atTop (nhds 0) := by
    -- The fixed positive prefactor does not change the vanishing power-law limit.
    simpa using Filter.Tendsto.const_mul pref h_power_zero
  have h_pos_eventually :
      ∀ᶠ n in Filter.atTop, scaledMesh b c p q σ n t ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [] with n
    -- The scaled mesh is positive for every `n`, so the limit lands in `Ioi 0`.
    exact
      scaledMesh_pos
        (b := b) (c := c) (p := p) (q := q) (σ := σ)
        h_b h_c h_p h_q h_σ h_nonsaturated h_t n
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, h_pos_eventually⟩
  -- Replace the mesh by its explicit constant-times-power law before taking the limit.
  refine Filter.Tendsto.congr' ?_ h_limit_zero
  refine Filter.Eventually.of_forall ?_
  intro n
  dsimp
  symm
  rw [scaledMesh_eq_constant_mul_power
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_t n]

/-- Regardless of the regime, the product
`(n.succ : ℝ) * scaledMesh` tends to `+∞` on the normalized benchmark scale. -/
lemma scaledMesh_mul_tendsto_atTop
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n.succ : ℝ) * scaledMesh b c p q σ n t)
      Filter.atTop Filter.atTop := by
  let a : ℝ := 1 / p - 1 / q
  let pref : ℝ :=
    ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
        (σ ^ 2) ^ (p / q)) ^ (1 / p))
  have h_succ_tendsto_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n.succ : ℝ)) Filter.atTop Filter.atTop := by
    simpa [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have h_pref_pos : 0 < pref := by
    -- The fixed mesh prefactor is positive because every coefficient in the
    -- predictive benchmark constant is positive.
    have h_betaConst_pos : 0 < TikhonovPredictiveRisk.betaPredConstant b c p q := by
      rw [TikhonovPredictiveRisk.betaPredConstant_def]
      refine Real.rpow_pos_of_pos ?_ _
      exact
        div_pos
          (TikhonovPredictiveRisk.predictiveRiskC2_pos c p h_c h_p)
          (mul_pos (by linarith)
            (TikhonovPredictiveRisk.predictiveRiskC1_pos b c p q h_b h_c h_p h_q h_nonsaturated))
    positivity
  have h_exp_pos : 0 < 1 + a := by
    -- The extra `n` factor turns the benchmark mesh exponent positive in every regime.
    simpa [a] using betaPredScaleMeshMulExponent_pos (p := p) (q := q) h_p h_q
  have h_power_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (n.succ : ℝ) ^ (1 + a)) Filter.atTop Filter.atTop := by
    exact (tendsto_rpow_atTop h_exp_pos).comp h_succ_tendsto_atTop
  have h_rewrite :
      (fun n : ℕ ↦ (n.succ : ℝ) * scaledMesh b c p q σ n t) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ pref * (n.succ : ℝ) ^ (1 + a) := by
    refine Filter.Eventually.of_forall ?_
    intro n
    dsimp
    rw [scaledMesh_eq_constant_mul_power
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n]
    have h_nsucc_pos : 0 < (n.succ : ℝ) := by
      positivity
    have h_mul_rpow :
        (n.succ : ℝ) * (n.succ : ℝ) ^ a = (n.succ : ℝ) ^ (1 + a) := by
      calc
        (n.succ : ℝ) * (n.succ : ℝ) ^ a
            = (n.succ : ℝ) ^ (1 : ℝ) * (n.succ : ℝ) ^ a := by simp
        _ = (n.succ : ℝ) ^ ((1 : ℝ) + a) := by rw [← Real.rpow_add h_nsucc_pos]
        _ = (n.succ : ℝ) ^ (1 + a) := by rfl
    calc
      (n.succ : ℝ) * (pref * (n.succ : ℝ) ^ a)
          = pref * ((n.succ : ℝ) * (n.succ : ℝ) ^ a) := by ring
      _ = pref * ((n.succ : ℝ) ^ (1 + a)) := by rw [h_mul_rpow]
  -- After rewriting to a positive constant times a positive power, the product
  -- diverges by the standard real-power asymptotic.
  refine Filter.Tendsto.congr' h_rewrite.symm ?_
  exact Filter.Tendsto.const_mul_atTop h_pref_pos h_power_atTop

/-- Away from the normalized benchmark `t = 1`, the
scalar carrier produced by the small-mesh asymptotic has the same sign as
`t - 1`. -/
lemma balanceCarrier_sign_offNeighborhood
    (h_p : 1 < p) (h_q : 1 < q)
    {ε t : ℝ} (h_t : 0 < t) (h_ε : 0 < ε) (h_ε_lt_one : ε < 1)
    (h_dist : ε ≤ dist t 1) :
    (t - 1) *
        (t ^ (((q - 1) / p) - 1) - t ^ (-(1 / p) - 1)) >
      0 := by
  have h_p_pos : 0 < p := by
    linarith
  have h_q_pos : 0 < q := by
    linarith
  have h_q_div_p_pos : 0 < q / p := div_pos h_q_pos h_p_pos
  have hsplit :
      t ^ (((q - 1) / p) - 1) - t ^ (-(1 / p) - 1) =
        t ^ (-(1 / p) - 1) * (t ^ (q / p) - 1) := by
    -- Rewrite the carrier so the sign is controlled only by `t ^ (q / p) - 1`.
    have hexp :
        (-(1 / p) - 1) + q / p = ((q - 1) / p) - 1 := by
      field_simp [ne_of_gt h_p_pos]
      ring
    calc
      t ^ (((q - 1) / p) - 1) - t ^ (-(1 / p) - 1)
          = t ^ ((-(1 / p) - 1) + q / p) - t ^ (-(1 / p) - 1) := by rw [hexp]
      _ = t ^ (-(1 / p) - 1) * t ^ (q / p) - t ^ (-(1 / p) - 1) := by
            rw [Real.rpow_add h_t]
      _ = t ^ (-(1 / p) - 1) * (t ^ (q / p) - 1) := by ring
  rcases le_one_sub_or_one_add_le_of_le_dist h_dist with h_left | h_right
  · -- On the left of the `ε`-gap, both factors are negative.
    have h_t_lt_one : t < 1 := lt_of_le_of_lt h_left (by linarith)
    have h_rpow_lt_one : t ^ (q / p) < 1 := by
      simpa using Real.rpow_lt_rpow h_t.le h_t_lt_one h_q_div_p_pos
    have h_pref_pos : 0 < t ^ (-(1 / p) - 1) := Real.rpow_pos_of_pos h_t _
    have h_carrier_neg :
        t ^ (((q - 1) / p) - 1) - t ^ (-(1 / p) - 1) < 0 := by
      rw [hsplit]
      have h_inner_neg : t ^ (q / p) - 1 < 0 := by
        linarith
      exact mul_neg_of_pos_of_neg h_pref_pos h_inner_neg
    have h_t_minus_one_neg : t - 1 < 0 := by
      linarith
    exact mul_pos_of_neg_of_neg h_t_minus_one_neg h_carrier_neg
  · -- On the right of the `ε`-gap, both factors are positive.
    have h_one_lt_t : 1 < t := by
      linarith
    have h_one_lt_rpow : 1 < t ^ (q / p) := by
      simpa using
        Real.rpow_lt_rpow (show 0 ≤ (1 : ℝ) by positivity) h_one_lt_t h_q_div_p_pos
    have h_pref_pos : 0 < t ^ (-(1 / p) - 1) := Real.rpow_pos_of_pos h_t _
    have h_carrier_pos :
        0 < t ^ (((q - 1) / p) - 1) - t ^ (-(1 / p) - 1) := by
      rw [hsplit]
      have h_inner_pos : 0 < t ^ (q / p) - 1 := by
        linarith
      exact mul_pos h_pref_pos h_inner_pos
    have h_t_minus_one_pos : 0 < t - 1 := by
      linarith
    exact mul_pos h_t_minus_one_pos h_carrier_pos

/-- In the balanced regime `q = p`, the normalized
mesh profile no longer depends on `n`. -/
lemma scaledMesh_eq_fixedMesh_of_q_eq_p
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (h_qp : q = p) {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    scaledMesh b c p q σ n t =
      (((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
            (σ ^ 2) ^ (p / q)) ^ (1 / p))) := by
  -- Specialize the explicit mesh power law to the zero exponent `1 / p - 1 / q = 0`.
  rw [scaledMesh_eq_constant_mul_power
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_t n]
  rw [h_qp, sub_self, Real.rpow_zero]
  ring

/-- In the balanced regime, the benchmark mesh freezes
to a single positive scale depending only on `t`. -/
abbrev scaledExpectedObjectiveBalance_qEqPFixedMesh
    (b c p q σ : ℝ) (t : ℝ) : ℝ :=
  ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
        (σ ^ 2) ^ (p / q)) ^ (1 / p))

/-- The fixed mesh used in the `q = p` branch is
strictly positive on the positive normalized scale. -/
lemma scaledExpectedObjectiveBalance_qEqPFixedMesh_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (h_qp : q = p) {t : ℝ} (h_t : 0 < t) :
    0 < scaledExpectedObjectiveBalance_qEqPFixedMesh b c p q σ t := by
  -- Reuse the positive `scaledMesh` formula once, then freeze the balanced
  -- branch mesh with the `q = p` normalization.
  have h_mesh_pos :
      0 < scaledMesh b c p q σ 0 t := by
    exact
      scaledMesh_pos
        (b := b) (c := c) (p := p) (q := q) (σ := σ)
        h_b h_c h_p h_q h_σ h_nonsaturated h_t 0
  rw [scaledMesh_eq_fixedMesh_of_q_eq_p
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_qp h_t 0] at h_mesh_pos
  simpa [scaledExpectedObjectiveBalance_qEqPFixedMesh] using h_mesh_pos

/-- The `q < p` branch is driven by the same scalar
carrier as the predictive-risk derivative on the normalized `β_pred` scale. -/
abbrev balanceCarrier
    (p q t : ℝ) : ℝ :=
  t ^ (((q - 1) / p) - 1) - t ^ (-(1 / p) - 1)

/-- Away from `t = 1`, the small-mesh carrier admits a
uniform positive gap constant depending only on `ε`. -/
abbrev balanceCarrierGapConstant
    (p q ε : ℝ) : ℝ :=
  min (1 - (1 - ε) ^ (q / p)) ((1 + ε) ^ (q / p) - 1)

/-- The away-from-`1` gap constant in the carrier
lower bound is strictly positive. -/
lemma balanceCarrierGapConstant_pos
    (h_p : 1 < p) (h_q : 1 < q)
    {ε : ℝ} (h_ε : 0 < ε) (h_ε_lt_one : ε < 1) :
    0 < balanceCarrierGapConstant p q ε := by
  let a : ℝ := q / p
  have h_p_pos : 0 < p := by
    linarith
  have h_q_pos : 0 < q := by
    linarith
  have h_a_pos : 0 < a := by
    dsimp [a]
    exact div_pos h_q_pos h_p_pos
  have h_left_pos : 0 < 1 - (1 - ε) ^ a := by
    -- The left gap is positive because `0 < 1 - ε < 1` and the exponent `q / p` is positive.
    have h_base_nonneg : 0 ≤ 1 - ε := by
      linarith
    have h_base_lt_one : 1 - ε < 1 := by
      linarith
    have h_pow_lt_one : (1 - ε) ^ a < 1 := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow h_base_nonneg h_base_lt_one h_a_pos
    linarith
  have h_right_pos : 0 < (1 + ε) ^ a - 1 := by
    -- The right gap is positive because `1 + ε > 1` and positive powers preserve that inequality.
    have h_pow_gt_one : 1 < (1 + ε) ^ a := by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow (show 0 ≤ (1 : ℝ) by positivity) (by linarith) h_a_pos
    linarith
  -- The minimum of two positive gap constants is still positive.
  exact lt_min h_left_pos h_right_pos

/-- Away from `t = 1`, the absolute value of the
small-mesh carrier dominates its positive prefactor by a uniform `ε`-gap. -/
lemma balanceCarrier_abs_lowerBound_offNeighborhood
    (h_p : 1 < p) (h_q : 1 < q)
    {ε t : ℝ} (h_t : 0 < t) (h_ε : 0 < ε) (h_ε_lt_one : ε < 1)
    (h_dist : ε ≤ dist t 1) :
    balanceCarrierGapConstant p q ε * t ^ (-(1 / p) - 1) ≤
      |balanceCarrier p q t| := by
  let a : ℝ := q / p
  let pref : ℝ := t ^ (-(1 / p) - 1)
  have h_p_pos : 0 < p := by
    linarith
  have h_q_pos : 0 < q := by
    linarith
  have h_a_pos : 0 < a := by
    dsimp [a]
    exact div_pos h_q_pos h_p_pos
  have h_pref_pos : 0 < pref := by
    -- The explicit prefactor is positive on the positive half-line.
    dsimp [pref]
    exact Real.rpow_pos_of_pos h_t _
  have hsplit :
      balanceCarrier p q t =
        pref * (t ^ a - 1) := by
    -- Factor the carrier so only the scalar gap `t ^ (q / p) - 1` controls the sign.
    dsimp [balanceCarrier, pref, a]
    have hexp :
        (-(1 / p) - 1) + q / p = ((q - 1) / p) - 1 := by
      field_simp [ne_of_gt h_p_pos]
      ring
    calc
      t ^ (((q - 1) / p) - 1) - t ^ (-(1 / p) - 1)
          = t ^ ((-(1 / p) - 1) + q / p) - t ^ (-(1 / p) - 1) := by rw [hexp]
      _ = t ^ (-(1 / p) - 1) * t ^ (q / p) - t ^ (-(1 / p) - 1) := by
            rw [Real.rpow_add h_t]
      _ = pref * (t ^ a - 1) := by
            dsimp [pref, a]
            ring
  rcases le_one_sub_or_one_add_le_of_le_dist h_dist with h_left | h_right
  · have h_one_sub_pos : 0 < 1 - ε := by
      linarith
    have h_one_sub_nonneg : 0 ≤ 1 - ε := by
      linarith
    have h_pow_le : t ^ a ≤ (1 - ε) ^ a := by
      exact Real.rpow_le_rpow h_t.le h_left h_a_pos.le
    have h_pow_lt_one : (1 - ε) ^ a < 1 := by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow h_one_sub_nonneg
          (show 1 - ε < (1 : ℝ) by linarith) h_a_pos
    have h_inner_neg : t ^ a - 1 < 0 := by
      linarith
    have h_abs :
        |balanceCarrier p q t| =
          pref * (1 - t ^ a) := by
      -- On the left of the gap, the scalar carrier is negative, so the absolute value flips the sign.
      rw [hsplit, abs_of_neg]
      · ring
      · exact mul_neg_of_pos_of_neg h_pref_pos h_inner_neg
    have h_gap_le :
        balanceCarrierGapConstant p q ε ≤ 1 - t ^ a := by
      -- The uniform left-side gap is controlled by `1 - (1 - ε)^(q / p)`.
      calc
        balanceCarrierGapConstant p q ε ≤ 1 - (1 - ε) ^ a := by
          dsimp [balanceCarrierGapConstant, a]
          exact min_le_left _ _
        _ ≤ 1 - t ^ a := by
          linarith
    have h_mul_le :
        balanceCarrierGapConstant p q ε * pref ≤ pref * (1 - t ^ a) := by
      simpa [mul_comm] using
        (mul_le_mul_of_nonneg_right h_gap_le (le_of_lt h_pref_pos))
    simpa [pref] using h_mul_le.trans_eq h_abs.symm
  · have h_pow_ge : (1 + ε) ^ a ≤ t ^ a := by
      exact Real.rpow_le_rpow (show 0 ≤ 1 + ε by linarith) h_right h_a_pos.le
    have h_inner_pos : 0 < t ^ a - 1 := by
      have h_pow_gt_one : 1 < (1 + ε) ^ a := by
        simpa [Real.rpow_one] using
          Real.rpow_lt_rpow (show 0 ≤ (1 : ℝ) by positivity)
            (show (1 : ℝ) < 1 + ε by linarith) h_a_pos
      linarith
    have h_abs :
        |balanceCarrier p q t| =
          pref * (t ^ a - 1) := by
      -- On the right of the gap, the scalar carrier is already positive.
      rw [hsplit, abs_of_pos]
      exact mul_pos h_pref_pos h_inner_pos
    have h_gap_le :
        balanceCarrierGapConstant p q ε ≤ t ^ a - 1 := by
      -- The uniform right-side gap is controlled by `(1 + ε)^(q / p) - 1`.
      calc
        balanceCarrierGapConstant p q ε ≤ (1 + ε) ^ a - 1 := by
          dsimp [balanceCarrierGapConstant, a]
          exact min_le_right _ _
        _ ≤ t ^ a - 1 := by
          linarith
    have h_mul_le :
        balanceCarrierGapConstant p q ε * pref ≤ pref * (t ^ a - 1) := by
      simpa [mul_comm] using
        (mul_le_mul_of_nonneg_right h_gap_le (le_of_lt h_pref_pos))
    simpa [pref] using h_mul_le.trans_eq h_abs.symm

/-- The comparison term in the scaled balance uses the predictive derivative
prefactor evaluated at `β_pred(n.succ)`. -/
abbrev scaledBalanceMainPrefactor
    (b c p q σ : ℝ) (n : ℕ) : ℝ :=
  ((q - 1) / p) *
    TikhonovPredictiveRisk.predictiveRiskC1 b c p q *
      (TikhonovPredictiveRisk.betaPred b c p q σ n.succ) ^ ((q - 1) / p)

/-- The remainder obtained by subtracting the predictive main term from the scaled
GCV balance. -/
abbrev scaledBalanceRemainder
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  scaledExpectedObjectiveBalance b c p q σ n t -
    scaledBalanceMainPrefactor b c p q σ n *
      balanceCarrier p q t

/-- Under the positive nonsaturated predictive-risk hypotheses, the prefactor
in the scaled balance is strictly positive at every sample size `n.succ`. -/
lemma scaledBalanceMainPrefactor_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (n : ℕ) :
    0 < scaledBalanceMainPrefactor b c p q σ n := by
  have h_p_pos : 0 < p := by
    linarith
  have h_qm1_pos : 0 < q - 1 := by
    linarith
  have h_beta_pos :
      0 < TikhonovPredictiveRisk.betaPred b c p q σ n.succ := by
    -- The predictive benchmark stays positive on the shifted data-size scale.
    exact
      TikhonovPredictiveRisk.betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated
        ⟨n.succ, Nat.succ_pos n⟩
  -- Every factor in the normalized predictive derivative prefactor is positive.
  dsimp [scaledBalanceMainPrefactor]
  exact mul_pos
    (mul_pos
      (div_pos h_qm1_pos h_p_pos)
      (TikhonovPredictiveRisk.predictiveRiskC1_pos b c p q h_b h_c h_p h_q h_nonsaturated)
      )
    (Real.rpow_pos_of_pos h_beta_pos _)

/-- The `q < p` branch is exactly the predictive
derivative carrier times its positive main prefactor plus a named remainder. -/
lemma scaledBalance_eq_main_add_remainder
    (b c p q σ : ℝ) (n : ℕ) (t : ℝ) :
    scaledExpectedObjectiveBalance b c p q σ n t =
      scaledBalanceMainPrefactor b c p q σ n *
          balanceCarrier p q t +
        scaledBalanceRemainder b c p q σ n t := by
  -- Package the exact normalization so the eventual sign proof only needs a
  -- separate domination estimate for the named remainder.
  dsimp [scaledBalanceRemainder]
  ring

/-- In the balanced regime `q = p`, the sign problem
for the normalized balance term should be handled by the fixed-mesh profile. -/
lemma scaledExpectedObjectiveBalance_qEqP_eq_fixedQuadratureBalance
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (h_qp : q = p) {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    let h := scaledExpectedObjectiveBalance_qEqPFixedMesh b c p q σ t
    scaledExpectedObjectiveBalance b c p q σ n t =
      ((((2 * p * b * c / (n.succ : ℝ)) * h ^ (2 * p - 2) *
            KernelMoment.quadratureSum p 3 0 n.succ h) +
          ((2 * p * σ ^ 2 / ((n.succ : ℝ) * h ^ 2)) *
            KernelMoment.quadratureSum p 3 (2 * p) n.succ h)) *
        meshProfileDefect p n h) -
      (2 : ℝ) *
        (((b * c * h ^ (2 * p - 1) / (n.succ : ℝ)) *
            KernelMoment.quadratureSum p 2 0 n.succ h) +
          ((σ ^ 2 / ((n.succ : ℝ) * h)) *
            KernelMoment.quadratureSum p 2 (2 * p) n.succ h)) *
        ((p / ((n.succ : ℝ) * h ^ 2)) *
          KernelMoment.quadratureSum p 2 p n.succ h) := by
  -- Rewrite the exact balance once, then freeze the mesh and the `p - q`
  -- exponent so the balanced branch can work with a fixed-step profile.
  rw [scaledExpectedObjectiveBalance_eq_quadratureBalance
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_t n]
  rw [scaledMesh_eq_fixedMesh_of_q_eq_p
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_qp h_t n]
  have h_exp_two : p + p - 2 = 2 * p - 2 := by ring
  have h_exp_one : p + p - 1 = 2 * p - 1 := by ring
  have h_sub : p - p = (0 : ℝ) := by ring
  simp only [scaledExpectedObjectiveBalance_qEqPFixedMesh, h_qp, h_exp_two, h_exp_one, h_sub]

/-- Rewriting the balance with the explicit
power-law mesh isolates the exact large-mesh spelling used in the `p < q`
branch. -/
lemma scaledExpectedObjectiveBalance_eq_explicitMeshQuadratureBalance
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    let h :=
      ((((t * TikhonovPredictiveRisk.betaPredConstant b c p q) / c) *
            (σ ^ 2) ^ (p / q)) ^ (1 / p)) *
        (n.succ : ℝ) ^ (1 / p - 1 / q)
    scaledExpectedObjectiveBalance b c p q σ n t =
      ((((2 * p * b * c / (n.succ : ℝ)) * h ^ (p + q - 2) *
            KernelMoment.quadratureSum p 3 (p - q) n.succ h) +
          ((2 * p * σ ^ 2 / ((n.succ : ℝ) * h ^ 2)) *
            KernelMoment.quadratureSum p 3 (2 * p) n.succ h)) *
        meshProfileDefect p n h) -
      (2 : ℝ) *
        (((b * c * h ^ (p + q - 1) / (n.succ : ℝ)) *
            KernelMoment.quadratureSum p 2 (p - q) n.succ h) +
          ((σ ^ 2 / ((n.succ : ℝ) * h)) *
            KernelMoment.quadratureSum p 2 (2 * p) n.succ h)) *
        ((p / ((n.succ : ℝ) * h ^ 2)) *
          KernelMoment.quadratureSum p 2 p n.succ h) := by
  -- Normalize the mesh with the explicit constant-times-power law before the
  -- large-mesh branch factors out its dominant scale.
  simpa [scaledMesh_eq_constant_mul_power
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_t n] using
    (scaledExpectedObjectiveBalance_eq_quadratureBalance
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated h_t n)

end TikhonovGcv
