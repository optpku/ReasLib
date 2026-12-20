/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.InverseProblems.SourceCondition
public import ReasLib.Analysis.InverseProblems.Tikhonov.Objective
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerRisk.Optimality
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic
import Mathlib.Data.PNat.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Spectral risk for Tikhonov estimation

Under exact power laws, the Tikhonov bias and variance summands rescale to
kernel quadrature terms. An eventual spectral decomposition of the expected
squared error yields the exact scalar power-risk model with a nullspace floor.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace ContinuousLinearMap.SingularSystem

universe u v w

variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Subtracting the nullspace component preserves every generalized Fourier
coefficient of an infinite singular system, since the right singular vectors lie in the kernel
orthogonal complement. -/
lemma fourierCoeff_sub_nullspaceComponent
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤)
    (fTrue : H) (i : ℕ+) :
    S.generalizedFourierCoefficientSequence h_length
      (fTrue - FilterRegularization.nullspaceComponent K fTrue) i =
      S.generalizedFourierCoefficientSequence h_length fTrue i := by
  let u : H := (S.rightBasis (S.natIndex h_length i.natPred) : H)
  have hu_mem : u ∈ K.kerᗮ := by
    -- The right singular basis already lands in the orthogonal complement bundle.
    exact Submodule.coe_mem _
  have hnull_inner :
      inner ℝ u (FilterRegularization.nullspaceComponent K fTrue) = 0 := by
    -- Rewrite the nullspace component through the orthogonal projection onto `K.kerᗮ`.
    rw [FilterRegularization.nullspaceComponent_eq_sub_orthogonalProjection, inner_eq_zero_symm]
    simpa [u] using
      (Submodule.starProjection_inner_eq_zero
        (K := K.kerᗮ) fTrue u hu_mem)
  -- Expand the coefficient once and eliminate the nullspace term by orthogonality.
  rw [ContinuousLinearMap.SingularSystem.generalizedFourierCoefficientSequence_apply,
    ContinuousLinearMap.SingularSystem.generalizedFourierCoefficientSequence_apply]
  change inner ℝ u (fTrue - FilterRegularization.nullspaceComponent K fTrue) =
    inner ℝ u fTrue
  rw [inner_sub_right, hnull_inner, sub_zero]

end ContinuousLinearMap.SingularSystem

namespace TikhonovEstimation

universe u v w

section

variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable {fTrue : H} {b c p q : ℝ}

/-- For positive reals, the quotient power
splits into a numerator power and an inverse denominator power. -/
private lemma div_rpow_eq_mul_rpow_neg
    {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x / y) ^ a = x ^ a * y ^ (-a) := by
  rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hx) (inv_nonneg.mpr hy.le), Real.inv_rpow hy.le]
  rw [show (y ^ a)⁻¹ = y ^ (-a) by rw [← Real.rpow_neg hy.le]]

/-- The quadrature step `h = (α / c) ^ (1 / p)`
recovers the base ratio `α / c` after taking the `p`-th real power. -/
private lemma rescaledStep_rpow_eq_ratio
    {α : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) :
    (((α / c) ^ (1 / p)) ^ p) = α / c := by
  have hp_ne : p ≠ 0 := by
    linarith [hp]
  have hαc_pos : 0 < α / c := by
    exact div_pos hα hc
  calc
    ((α / c) ^ (1 / p)) ^ p = (α / c) ^ ((1 / p) * p) := by
      rw [← Real.rpow_mul (le_of_lt hαc_pos)]
    _ = (α / c) ^ (1 : ℝ) := by
      congr 2
      field_simp [hp_ne]
    _ = α / c := by
      rw [Real.rpow_one]

/-- After rescaling by `h = (α / c) ^ (1 / p)`, the
mode variable `(i * h)^p` matches the algebraic ratio `(i ^ p) * (α / c)`. -/
private lemma rescaledMode_rpow_eq_ratio
    {α : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) (i : ℕ+) :
    (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) = (i : ℝ) ^ p * (α / c) := by
  have hi_pos : 0 < (i : ℝ) := by
    exact_mod_cast i.2
  have hstep_pos : 0 < ((α / c) ^ (1 / p)) := by
    exact Real.rpow_pos_of_pos (div_pos hα hc) (1 / p)
  -- Rewrite the rescaled mode power with `Real.mul_rpow`, then substitute the
  -- base ratio recovered by the `p`-th power of the step.
  calc
    (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)
        = (i : ℝ) ^ p * (((α / c) ^ (1 / p)) ^ p) := by
            rw [Real.mul_rpow hi_pos.le hstep_pos.le]
    _ = (i : ℝ) ^ p * (α / c) := by
          rw [rescaledStep_rpow_eq_ratio (c := c) (p := p) (α := α) hα hc hp]

/-- The Tikhonov denominator `α + c i^{-p}` factors
through the rescaled mode variable `((i : ℝ) * (α / c) ^ (1 / p)) ^ p`. -/
private lemma tikhonovDenominator_eq_rescaledMode
    {α : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) (i : ℕ+) :
    α + c * (i : ℝ) ^ (-p) =
      c * (i : ℝ) ^ (-p) *
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) := by
  have hi_pos : 0 < (i : ℝ) := by
    exact_mod_cast i.2
  have hi_cancel : (i : ℝ) ^ (-p) * (i : ℝ) ^ p = 1 := by
    rw [← Real.rpow_add hi_pos, neg_add_cancel, Real.rpow_zero]
  have hscale_cancel : c * (α / c) = α := by
    field_simp [hc.ne']
  have hfirst :
      c * (i : ℝ) ^ (-p) * ((i : ℝ) ^ p * (α / c)) = α := by
    calc
      c * (i : ℝ) ^ (-p) * ((i : ℝ) ^ p * (α / c))
          = (c * (α / c)) * ((i : ℝ) ^ (-p) * (i : ℝ) ^ p) := by ring
      _ = α := by rw [hscale_cancel, hi_cancel, mul_one]
  -- First rewrite the `α` term through the same `i`-mode factor, then replace
  -- the mode power by the rescaled expression `((i : ℝ) * h)^p`.
  calc
    α + c * (i : ℝ) ^ (-p)
        = c * (i : ℝ) ^ (-p) * ((i : ℝ) ^ p * (α / c)) +
            c * (i : ℝ) ^ (-p) := by
              rw [hfirst]
    _ = c * (i : ℝ) ^ (-p) * (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) +
          c * (i : ℝ) ^ (-p) := by
            rw [rescaledMode_rpow_eq_ratio (c := c) (p := p) (α := α) hα hc hp i]
    _ = c * (i : ℝ) ^ (-p) *
          (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) := by
            ring

/-- After introducing the rescaled step
`h = (α / c) ^ (1 / p)`, the remaining coefficient in the variance summand
collapses to the stable factor `c⁻¹`. -/
private lemma rescaledVarianceCoefficient_eq_inv
    {α : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) :
    c ^ (1 / p) * α ^ (-(p + 1) / p) * ((((α / c) ^ (1 / p))) ^ (p + 1)) =
      c ^ (-(1 : ℝ)) := by
  have hp_ne : p ≠ 0 := by
    linarith
  have hαc_pos : 0 < α / c := by
    exact div_pos hα hc
  have hmul : (1 / p) * (p + 1) = (p + 1) / p := by
    field_simp [hp_ne]
  have hdiv :
      (α / c) ^ ((p + 1) / p) = α ^ ((p + 1) / p) * c ^ (-((p + 1) / p)) := by
    -- Rewrite the quotient power into separate numerator and denominator powers.
    rw [div_eq_mul_inv, Real.mul_rpow hα.le (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le]
    rw [show (c ^ ((p + 1) / p))⁻¹ = c ^ (-((p + 1) / p)) by
      rw [← Real.rpow_neg hc.le]]
  have hcexp : (1 / p) + -((p + 1) / p) = (-1 : ℝ) := by
    field_simp [hp_ne]
    ring
  have hαexp : (-(p + 1) / p) + (p + 1) / p = (0 : ℝ) := by
    ring
  -- First package the rescaled step as a single quotient power, then cancel the
  -- `α` and `c` exponents separately.
  calc
    c ^ (1 / p) * α ^ (-(p + 1) / p) * ((((α / c) ^ (1 / p))) ^ (p + 1))
        = c ^ (1 / p) * α ^ (-(p + 1) / p) * ((α / c) ^ ((p + 1) / p)) := by
            rw [← Real.rpow_mul (le_of_lt hαc_pos)]
            rw [hmul]
    _ = c ^ (1 / p) * α ^ (-(p + 1) / p) *
          (α ^ ((p + 1) / p) * c ^ (-((p + 1) / p))) := by
            rw [hdiv]
    _ = (c ^ (1 / p) * c ^ (-((p + 1) / p))) *
          (α ^ (-(p + 1) / p) * α ^ ((p + 1) / p)) := by
            ring
    _ = c ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_add hc (1 / p) (-((p + 1) / p))]
          rw [← Real.rpow_add hα (-(p + 1) / p) ((p + 1) / p)]
          rw [hcexp, hαexp, Real.rpow_neg_one, Real.rpow_zero, mul_one]

/-- After factoring the Tikhonov denominator through
the rescaled mode `((i : ℝ) * (α / c) ^ (1 / p)) ^ p`, the variance summand
reduces to the stable spectral core `c⁻¹ * i^p / (1 + ((i h)^p))^2`. -/
private lemma tikhonovVarianceDenominator_normalForm
    {α : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) (i : ℕ+) :
    (c * (i : ℝ) ^ (-p) / (α + c * (i : ℝ) ^ (-p))) ^ 2 / (c * (i : ℝ) ^ (-p)) =
      c ^ (-(1 : ℝ)) * (i : ℝ) ^ p /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
  let A : ℝ := c * (i : ℝ) ^ (-p)
  let B : ℝ := 1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)
  have hi_pos : 0 < (i : ℝ) := by
    exact_mod_cast i.2
  have hA_pos : 0 < A := by
    dsimp [A]
    exact mul_pos hc (Real.rpow_pos_of_pos hi_pos (-p))
  have hstep_pos : 0 < ((α / c) ^ (1 / p)) := by
    exact Real.rpow_pos_of_pos (div_pos hα hc) (1 / p)
  have hB_pos : 0 < B := by
    dsimp [B]
    have hmode_pos : 0 < (i : ℝ) * ((α / c) ^ (1 / p)) := by
      exact mul_pos hi_pos hstep_pos
    have hpow_pos :
        0 < (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) := by
          exact Real.rpow_pos_of_pos hmode_pos p
    linarith
  have hi_cancel : (i : ℝ) ^ (-p) * (i : ℝ) ^ p = 1 := by
    rw [← Real.rpow_add hi_pos (-p) p, neg_add_cancel, Real.rpow_zero]
  have hAinv : A⁻¹ = c ^ (-(1 : ℝ)) * (i : ℝ) ^ p := by
    -- Convert the reciprocal of `c * i^{-p}` to the cheaper product `c⁻¹ * i^p`.
    dsimp [A]
    rw [Real.rpow_neg_one]
    field_simp [hc.ne', hi_pos.ne']
    exact hi_cancel.symm
  have hfrac :
      (c * (i : ℝ) ^ (-p) /
        (c * (i : ℝ) ^ (-p) * (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)))) =
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p))⁻¹ := by
    -- Cancel the common factor `c * i^{-p}` before squaring.
    field_simp [hA_pos.ne', hB_pos.ne']
  -- After the one-time denominator factorization, only the reciprocal of `A`
  -- remains, and that reciprocal is exactly the desired `c⁻¹ * i^p`.
  rw [tikhonovDenominator_eq_rescaledMode (c := c) (p := p) (α := α) hα hc hp i]
  rw [hfrac]
  calc
    ((1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p))⁻¹) ^ 2 / (c * (i : ℝ) ^ (-p))
        = (c * (i : ℝ) ^ (-p))⁻¹ /
            (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
              field_simp [hA_pos.ne', hB_pos.ne']
    _ = c ^ (-(1 : ℝ)) * (i : ℝ) ^ p /
          (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
            rw [hAinv]

/-- The Tikhonov variance summand rewrites exactly to
the `j = 2`, `s = p` kernel-moment integrand after the step rescaling
`h = (α / c) ^ (1 / p)`. -/
lemma varianceSummand_eq_quadratureIntegrand
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤)
    {α : ℝ}
    (hc : 0 < c) (hp : 1 < p)
    (h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (hα : 0 < α) (i : ℕ+) :
    SpectralFilter.tikhonov α (S.singularValueSequence h_length i ^ 2) ^ 2 /
        (S.singularValueSequence h_length i ^ 2) =
      c ^ (1 / p) * α ^ (-(p + 1) / p) *
        (((α / c) ^ (1 / p)) *
          KernelMoment.integrand p 2 p ((i : ℝ) * ((α / c) ^ (1 / p)))) := by
  have hstep_pos : 0 < ((α / c) ^ (1 / p)) := by
    exact Real.rpow_pos_of_pos (div_pos hα hc) (1 / p)
  have hstep_pow_succ :
      (((α / c) ^ (1 / p)) ^ (p + 1)) = ((α / c) ^ (1 / p)) * (α / c) := by
    -- Split the `(p + 1)`-power into the already normalized `p`-power and one
    -- extra factor of the rescaled step.
    calc
      (((α / c) ^ (1 / p)) ^ (p + 1))
          = (((α / c) ^ (1 / p)) ^ p) * (((α / c) ^ (1 / p)) ^ (1 : ℝ)) := by
              rw [Real.rpow_add hstep_pos p 1]
      _ = (α / c) * ((α / c) ^ (1 / p)) := by
            rw [rescaledStep_rpow_eq_ratio (c := c) (p := p) (α := α) hα hc hp, Real.rpow_one]
      _ = ((α / c) ^ (1 / p)) * (α / c) := by
            ring
  calc
    SpectralFilter.tikhonov α (S.singularValueSequence h_length i ^ 2) ^ 2 /
        (S.singularValueSequence h_length i ^ 2)
        = (c * (i : ℝ) ^ (-p) / (α + c * (i : ℝ) ^ (-p))) ^ 2 /
            (c * (i : ℝ) ^ (-p)) := by
              rw [h_singular i, SpectralFilter.tikhonov]
    _ = c ^ (-(1 : ℝ)) * (i : ℝ) ^ p /
          (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
            exact tikhonovVarianceDenominator_normalForm (c := c) (p := p) (α := α) hα hc hp i
    _ = (c ^ (1 / p) * α ^ (-(p + 1) / p) * (((α / c) ^ (1 / p)) ^ (p + 1))) *
          ((i : ℝ) ^ p /
            (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2) := by
              rw [rescaledVarianceCoefficient_eq_inv (c := c) (p := p) (α := α) hα hc hp]
              ring
    _ = c ^ (1 / p) * α ^ (-(p + 1) / p) *
          ((((α / c) ^ (1 / p)) ^ (p + 1)) *
            ((i : ℝ) ^ p /
              (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2)) := by
            ring
    _ = c ^ (1 / p) * α ^ (-(p + 1) / p) *
          (((α / c) ^ (1 / p)) *
            KernelMoment.integrand p 2 p ((i : ℝ) * ((α / c) ^ (1 / p)))) := by
              rw [KernelMoment.integrand_def]
              rw [rescaledMode_rpow_eq_ratio (c := c) (p := p) (α := α) hα hc hp i]
              rw [hstep_pow_succ]
              ring

/-- After factoring the Tikhonov denominator through
the rescaled mode `((i : ℝ) * (α / c) ^ (1 / p)) ^ p`, the bias core reduces
to the stable spectral expression `α² c⁻² i^(2p-q) / (1 + ((i h)^p))²`. -/
private lemma tikhonovBiasCore_normalForm
    {α : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) (i : ℕ+) :
    α ^ 2 * (i : ℝ) ^ (-q) / (α + c * (i : ℝ) ^ (-p)) ^ 2 =
      α ^ 2 * c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p - q) /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
  let A : ℝ := c * (i : ℝ) ^ (-p)
  let B : ℝ := 1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)
  have hi_pos : 0 < (i : ℝ) := by
    exact_mod_cast i.2
  have hA_pos : 0 < A := by
    dsimp [A]
    exact mul_pos hc (Real.rpow_pos_of_pos hi_pos (-p))
  have hstep_pos : 0 < ((α / c) ^ (1 / p)) := by
    exact Real.rpow_pos_of_pos (div_pos hα hc) (1 / p)
  have hB_pos : 0 < B := by
    dsimp [B]
    have hmode_pos : 0 < (i : ℝ) * ((α / c) ^ (1 / p)) := by
      exact mul_pos hi_pos hstep_pos
    have hpow_pos :
        0 < (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) := by
          exact Real.rpow_pos_of_pos hmode_pos p
    linarith
  have hAinvSq :
      (((c * (i : ℝ) ^ (-p)) ^ (2 : ℕ)) : ℝ)⁻¹ =
        c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p) := by
    have hApow2 :
        (((c * (i : ℝ) ^ (-p)) ^ (2 : ℕ)) : ℝ) =
          (c * (i : ℝ) ^ (-p)) ^ (2 : ℝ) := by
      simp
    have hpowi :
        ((i : ℝ) ^ (-p)) ^ (-(2 : ℝ)) = (i : ℝ) ^ (2 * p) := by
      calc
        ((i : ℝ) ^ (-p)) ^ (-(2 : ℝ)) = (i : ℝ) ^ ((-p) * (-(2 : ℝ))) := by
          rw [← Real.rpow_mul hi_pos.le (-p) (-(2 : ℝ))]
        _ = (i : ℝ) ^ (2 * p) := by
          congr 1
          ring
    -- Convert the reciprocal square of `c * i^{-p}` into separated `c` and `i`
    -- powers before recombining the `i`-exponents.
    calc
      (((c * (i : ℝ) ^ (-p)) ^ (2 : ℕ)) : ℝ)⁻¹
          = ((c * (i : ℝ) ^ (-p)) ^ (2 : ℝ))⁻¹ := by
              rw [hApow2]
      _ = (c * (i : ℝ) ^ (-p)) ^ (-(2 : ℝ)) := by
              simpa using (Real.rpow_neg hA_pos.le (2 : ℝ)).symm
      _ = c ^ (-(2 : ℝ)) * ((i : ℝ) ^ (-p)) ^ (-(2 : ℝ)) := by
            rw [Real.mul_rpow hc.le (Real.rpow_nonneg hi_pos.le (-p))]
      _ = c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p) := by
            rw [hpowi]
  have hi_exp :
      (i : ℝ) ^ (-q) * (i : ℝ) ^ (2 * p) = (i : ℝ) ^ (2 * p - q) := by
    rw [← Real.rpow_add hi_pos (-q) (2 * p)]
    congr 1
    ring
  rw [tikhonovDenominator_eq_rescaledMode (c := c) (p := p) (α := α) hα hc hp i, mul_pow]
  calc
    α ^ 2 * (i : ℝ) ^ (-q) /
        ((c * (i : ℝ) ^ (-p)) ^ 2 *
          (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2)
        =
      α ^ 2 * ((i : ℝ) ^ (-q) *
          (((c * (i : ℝ) ^ (-p)) ^ (2 : ℕ) : ℝ)⁻¹)) /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
          field_simp [hA_pos.ne', hB_pos.ne']
    _ =
      α ^ 2 * ((i : ℝ) ^ (-q) *
          (c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p))) /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
          rw [hAinvSq]
    _ =
      α ^ 2 * c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p - q) /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
          have hmix :
              (i : ℝ) ^ (-q) * (c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p)) =
                c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p - q) := by
            calc
              (i : ℝ) ^ (-q) * (c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p))
                  = c ^ (-(2 : ℝ)) * ((i : ℝ) ^ (-q) * (i : ℝ) ^ (2 * p)) := by
                      ring
              _ = c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p - q) := by
                    rw [hi_exp]
          rw [hmix]
          ring

/-- After rescaling by `h = (α / c) ^ (1 / p)`, the
bias coefficient collapses to the stable factor `α² c⁻²`. -/
private lemma rescaledBiasCoefficient_eq_sqInv
    {α : ℝ} (hα : 0 < α) (hc : 0 < c) (hp : 1 < p) :
    c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
        ((((α / c) ^ (1 / p))) ^ (2 * p - q + 1)) =
      α ^ 2 * c ^ (-(2 : ℝ)) := by
  have hp_ne : p ≠ 0 := by
    linarith
  have hαc_pos : 0 < α / c := by
    exact div_pos hα hc
  have hmul : (1 / p) * (2 * p - q + 1) = (2 * p - q + 1) / p := by
    field_simp [hp_ne]
  have hdiv :
      (α / c) ^ ((2 * p - q + 1) / p) =
        α ^ ((2 * p - q + 1) / p) * c ^ (-((2 * p - q + 1) / p)) := by
    -- Rewrite the quotient power into separate numerator and denominator powers.
    rw [div_eq_mul_inv, Real.mul_rpow hα.le (inv_nonneg.mpr hc.le), Real.inv_rpow hc.le]
    rw [show (c ^ ((2 * p - q + 1) / p))⁻¹ = c ^ (-((2 * p - q + 1) / p)) by
      rw [← Real.rpow_neg hc.le]]
  have hαexp :
      ((q - 1) / p) + (2 * p - q + 1) / p = (2 : ℝ) := by
    field_simp [hp_ne]
    ring
  have hcexp :
      (-(q - 1) / p) + -((2 * p - q + 1) / p) = (-2 : ℝ) := by
    field_simp [hp_ne]
    ring
  -- Package the rescaled step as one quotient power, then cancel the `α` and
  -- `c` exponents separately.
  calc
    c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
        ((((α / c) ^ (1 / p))) ^ (2 * p - q + 1))
        =
      c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
        ((α / c) ^ ((2 * p - q + 1) / p)) := by
          rw [← Real.rpow_mul (le_of_lt hαc_pos)]
          rw [hmul]
    _ =
      c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
        (α ^ ((2 * p - q + 1) / p) * c ^ (-((2 * p - q + 1) / p))) := by
          rw [hdiv]
    _ =
      (c ^ (-(q - 1) / p) * c ^ (-((2 * p - q + 1) / p))) *
        (α ^ ((q - 1) / p) * α ^ ((2 * p - q + 1) / p)) := by
          ring
    _ = α ^ 2 * c ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_add hc (-(q - 1) / p) (-((2 * p - q + 1) / p))]
          rw [← Real.rpow_add hα ((q - 1) / p) ((2 * p - q + 1) / p)]
          rw [hcexp, hαexp]
          simpa only [Real.rpow_two] using mul_comm (c ^ (-(2 : ℝ))) (α ^ (2 : ℝ))

/-- The Tikhonov bias summand rewrites exactly to the
`j = 2`, `s = 2p - q` kernel-moment integrand after the step rescaling
`h = (α / c) ^ (1 / p)`. -/
lemma biasSummand_eq_quadratureIntegrand
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤)
    {α : ℝ}
    (hc : 0 < c) (hp : 1 < p)
    (h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (h_fourier : S.HasAlgebraicFourierCoefficientSquareDecay h_length fTrue b q)
    (hα : 0 < α) (i : ℕ+) :
    (1 - SpectralFilter.tikhonov α (S.singularValueSequence h_length i ^ 2)) ^ 2 *
        (S.generalizedFourierCoefficientSequence h_length
          (fTrue - FilterRegularization.nullspaceComponent K fTrue) i) ^ 2 =
      b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
        (((α / c) ^ (1 / p)) *
          KernelMoment.integrand p 2 (2 * p - q) ((i : ℝ) * ((α / c) ^ (1 / p)))) := by
  have hi_pos : 0 < (i : ℝ) := by
    exact_mod_cast i.2
  have hstep_pos : 0 < ((α / c) ^ (1 / p)) := by
    exact Real.rpow_pos_of_pos (div_pos hα hc) (1 / p)
  have hfilter :
      1 - SpectralFilter.tikhonov α (S.singularValueSequence h_length i ^ 2) =
        α / (α + c * (i : ℝ) ^ (-p)) := by
    -- Rewrite the Tikhonov complement through the algebraic singular-value law.
    rw [h_singular i, SpectralFilter.tikhonov]
    field_simp [hα.ne', hc.ne', hi_pos.ne']
    ring
  have hstep_core :
      (((α / c) ^ (1 / p)) ^ (2 * p - q + 1)) *
          ((i : ℝ) ^ (2 * p - q) /
            (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2) =
        ((α / c) ^ (1 / p)) *
          ((((i : ℝ) * ((α / c) ^ (1 / p))) ^ (2 * p - q)) /
            (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2) := by
    have hmode_split :
        (((i : ℝ) * ((α / c) ^ (1 / p))) ^ (2 * p - q)) =
          (i : ℝ) ^ (2 * p - q) * (((α / c) ^ (1 / p)) ^ (2 * p - q)) := by
      rw [Real.mul_rpow hi_pos.le hstep_pos.le]
    have hstep_pow_succ :
        (((α / c) ^ (1 / p)) ^ (2 * p - q + 1)) =
          ((α / c) ^ (1 / p)) * (((α / c) ^ (1 / p)) ^ (2 * p - q)) := by
      calc
        (((α / c) ^ (1 / p)) ^ (2 * p - q + 1))
            = (((α / c) ^ (1 / p)) ^ (2 * p - q)) *
                (((α / c) ^ (1 / p)) ^ (1 : ℝ)) := by
                  rw [Real.rpow_add hstep_pos (2 * p - q) 1]
        _ = (((α / c) ^ (1 / p)) ^ (2 * p - q)) * ((α / c) ^ (1 / p)) := by
              rw [Real.rpow_one]
        _ = ((α / c) ^ (1 / p)) * (((α / c) ^ (1 / p)) ^ (2 * p - q)) := by
              ring
    -- Split `((i h)^(2p-q))` into its `i` and `h` factors once, then absorb
    -- the extra copy of `h` into the outside multiplier.
    calc
      (((α / c) ^ (1 / p)) ^ (2 * p - q + 1)) *
          ((i : ℝ) ^ (2 * p - q) /
            (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2)
          =
        ((α / c) ^ (1 / p)) *
          ((((α / c) ^ (1 / p)) ^ (2 * p - q)) *
            ((i : ℝ) ^ (2 * p - q) /
              (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2)) := by
              rw [hstep_pow_succ]
              ring
      _ =
        ((α / c) ^ (1 / p)) *
          ((((i : ℝ) * ((α / c) ^ (1 / p))) ^ (2 * p - q)) /
            (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2) := by
              rw [hmode_split]
              ring
  calc
    (1 - SpectralFilter.tikhonov α (S.singularValueSequence h_length i ^ 2)) ^ 2 *
        (S.generalizedFourierCoefficientSequence h_length
          (fTrue - FilterRegularization.nullspaceComponent K fTrue) i) ^ 2
        =
      (α / (α + c * (i : ℝ) ^ (-p))) ^ 2 * (b * (i : ℝ) ^ (-q)) := by
          rw [hfilter, S.fourierCoeff_sub_nullspaceComponent h_length fTrue i, h_fourier i]
    _ = b * (α ^ 2 * (i : ℝ) ^ (-q) / (α + c * (i : ℝ) ^ (-p)) ^ 2) := by
          field_simp [hα.ne', hc.ne', hi_pos.ne']
    _ =
      b *
        (α ^ 2 * c ^ (-(2 : ℝ)) * (i : ℝ) ^ (2 * p - q) /
          (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2) := by
            rw [tikhonovBiasCore_normalForm (c := c) (p := p) (q := q) (α := α) hα hc hp i]
    _ =
      b *
        ((c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
            ((((α / c) ^ (1 / p))) ^ (2 * p - q + 1))) *
          ((i : ℝ) ^ (2 * p - q) /
            (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2)) := by
              rw [rescaledBiasCoefficient_eq_sqInv (c := c) (p := p) (q := q) (α := α) hα hc hp]
              ring
    _ =
      b *
        (c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          ((((α / c) ^ (1 / p)) ^ (2 * p - q + 1)) *
            ((i : ℝ) ^ (2 * p - q) /
              (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2))) := by
            ring
    _ =
      b *
        (c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          (((α / c) ^ (1 / p)) *
            ((((i : ℝ) * ((α / c) ^ (1 / p))) ^ (2 * p - q)) /
              (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2))) := by
            rw [hstep_core]
    _ =
      b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
        (((α / c) ^ (1 / p)) *
          KernelMoment.integrand p 2 (2 * p - q) ((i : ℝ) * ((α / c) ^ (1 / p)))) := by
            rw [KernelMoment.integrand_def]
            ring

/-- The Tikhonov bias summand can also be rewritten
exactly through `adjointCompSourceSeries`, the
series of inverse-fourth-power-weighted squared Fourier coefficients. -/
lemma biasSummand_eq_sourceSeriesWeight
    {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤)
    {α : ℝ}
    (hc : 0 < c) (hp : 1 < p)
    (h_singular : S.HasAlgebraicSingularValueSquareDecay h_length c p)
    (hα : 0 < α) (i : ℕ+) :
    (1 - SpectralFilter.tikhonov α (S.singularValueSequence h_length i ^ 2)) ^ 2 *
        (S.generalizedFourierCoefficientSequence h_length
          (fTrue - FilterRegularization.nullspaceComponent K fTrue) i) ^ 2 =
      α ^ 2 * adjointCompSourceSeries S h_length fTrue i /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
  have hi_pos : 0 < (i : ℝ) := by
    exact_mod_cast i.2
  have hstep_pos : 0 < ((α / c) ^ (1 / p)) := by
    exact Real.rpow_pos_of_pos (div_pos hα hc) (1 / p)
  have hfilter :
      1 - SpectralFilter.tikhonov α (S.singularValueSequence h_length i ^ 2) =
        α / (α + c * (i : ℝ) ^ (-p)) := by
    -- Rewrite the Tikhonov complement through the algebraic singular-value law.
    rw [h_singular i, SpectralFilter.tikhonov]
    field_simp [hα.ne', hc.ne', hi_pos.ne']
    ring
  have hden_pos : 0 < 1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) := by
    have hmode_pos : 0 < (i : ℝ) * ((α / c) ^ (1 / p)) := by
      exact mul_pos hi_pos hstep_pos
    have hpow_pos : 0 < (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p) := by
      exact Real.rpow_pos_of_pos hmode_pos p
    linarith
  have hsv_pow_four :
      S.singularValueSequence h_length i ^ 4 =
        (c * (i : ℝ) ^ (-p)) ^ (2 : ℕ) := by
    -- Square the singular-value decay law one more time to match the source series.
    calc
      S.singularValueSequence h_length i ^ 4 =
          (S.singularValueSequence h_length i ^ 2) ^ (2 : ℕ) := by
            ring_nf
      _ = (c * (i : ℝ) ^ (-p)) ^ (2 : ℕ) := by
            rw [h_singular i]
  calc
    (1 - SpectralFilter.tikhonov α (S.singularValueSequence h_length i ^ 2)) ^ 2 *
        (S.generalizedFourierCoefficientSequence h_length
          (fTrue - FilterRegularization.nullspaceComponent K fTrue) i) ^ 2
        =
      (α / (α + c * (i : ℝ) ^ (-p))) ^ 2 *
        (S.generalizedFourierCoefficientSequence h_length fTrue i) ^ 2 := by
          rw [hfilter,
            S.fourierCoeff_sub_nullspaceComponent h_length fTrue i]
    _ =
      α ^ 2 *
        ((S.generalizedFourierCoefficientSequence h_length fTrue i) ^ 2 /
          (c * (i : ℝ) ^ (-p)) ^ (2 : ℕ)) /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
          rw [tikhonovDenominator_eq_rescaledMode (c := c) (p := p) (α := α) hα hc hp i]
          field_simp [hα.ne', hc.ne', hi_pos.ne', hden_pos.ne']
    _ =
      α ^ 2 *
        ((S.generalizedFourierCoefficientSequence h_length fTrue i) ^ 2 /
          (S.singularValueSequence h_length i ^ 4)) /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
          rw [hsv_pow_four]
    _ =
      α ^ 2 * adjointCompSourceSeries S h_length fTrue i /
        (1 + (((i : ℝ) * ((α / c) ^ (1 / p))) ^ p)) ^ 2 := by
          rw [adjointCompSourceSeries_apply]

end

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable (μ : MeasureTheory.Measure Ω)
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

variable (K : ℕ → H →L[ℝ] F)
variable (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
variable (h_length : ∀ n, (S n).length = ⊤)
variable (fTrue : H) (b c p q σ : ℝ)
variable (η : ℕ → Ω → F)
variable (Rtikh : ℕ → ℝ → F →L[ℝ] H)
variable (alphaE betaE : ℕ → ℝ)

/-- The expected estimation objective has an
exact quadrature-profile decomposition once the Tikhonov bias and variance
terms are rewritten through `h = (α / c) ^ (1 / p)`. -/
lemma expectedObjective_eq_quadratureProfile
    {n : ℕ} {α : ℝ}
    (hc : 0 < c) (hp : 1 < p) (hα : 0 < α)
    (h_decomposition :
      expectedObjective μ K Rtikh fTrue η n α =
        tsum (fun i : ℕ+ ↦
          (1 - SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2)) ^ 2 *
            ((S n).generalizedFourierCoefficientSequence (h_length n)
              (fTrue - FilterRegularization.nullspaceComponent (K n) fTrue) i) ^ 2) +
          nullspaceErrorFloor K fTrue n +
          (σ ^ 2 / (n : ℝ)) * tsum (fun i : ℕ+ ↦
            SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2) ^ 2 /
              ((S n).singularValueSequence (h_length n) i ^ 2)))
    (h_singular : (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourier : (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) :
    expectedObjective μ K Rtikh fTrue η n α =
      nullspaceErrorFloor K fTrue n +
        b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          KernelMoment.quadratureSeries p 2 (2 * p - q) ((α / c) ^ (1 / p)) +
        (σ ^ 2 / (n : ℝ)) * c ^ (1 / p) * α ^ (-(p + 1) / p) *
          KernelMoment.quadratureSeries p 2 p ((α / c) ^ (1 / p)) := by
  let h : ℝ := (α / c) ^ (1 / p)
  have hbias :
      (∑' i : ℕ+,
        (1 - SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2)) ^ 2 *
          ((S n).generalizedFourierCoefficientSequence (h_length n)
            (fTrue - FilterRegularization.nullspaceComponent (K n) fTrue) i) ^ 2) =
        b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          KernelMoment.quadratureSeries p 2 (2 * p - q) h := by
    -- Rewrite the bias series pointwise to the kernel-moment integrand and
    -- only then factor the constant through `tsum`.
    calc
      (∑' i : ℕ+,
        (1 - SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2)) ^ 2 *
          ((S n).generalizedFourierCoefficientSequence (h_length n)
            (fTrue - FilterRegularization.nullspaceComponent (K n) fTrue) i) ^ 2)
          =
        ∑' i : ℕ+, b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          (h * KernelMoment.integrand p 2 (2 * p - q) ((i : ℝ) * h)) := by
            refine tsum_congr ?_
            intro i
            simpa [h] using
              biasSummand_eq_quadratureIntegrand
                (S n) (h_length n) (fTrue := fTrue)
                (b := b) (c := c) (p := p) (q := q)
                (hc := hc) (hp := hp)
                (h_singular := h_singular)
                (h_fourier := h_fourier)
                (hα := hα) (i := i)
      _ =
        b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          (∑' i : ℕ+, h * KernelMoment.integrand p 2 (2 * p - q) ((i : ℝ) * h)) := by
            rw [tsum_mul_left]
      _ =
        b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          KernelMoment.quadratureSeries p 2 (2 * p - q) h := by
            rw [KernelMoment.quadratureSeries_eq_tsum_pnat]
  have hvariance :
      (∑' i : ℕ+,
        SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2) ^ 2 /
          ((S n).singularValueSequence (h_length n) i ^ 2)) =
        c ^ (1 / p) * α ^ (-(p + 1) / p) *
          KernelMoment.quadratureSeries p 2 p h := by
    -- The variance-side bridge is already isolated above; assemble it by the
    -- same `tsum_congr` then `quadratureSeries` route.
    calc
      (∑' i : ℕ+,
        SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2) ^ 2 /
          ((S n).singularValueSequence (h_length n) i ^ 2))
          =
        ∑' i : ℕ+, c ^ (1 / p) * α ^ (-(p + 1) / p) *
          (h * KernelMoment.integrand p 2 p ((i : ℝ) * h)) := by
            refine tsum_congr ?_
            intro i
            simpa [h] using
              varianceSummand_eq_quadratureIntegrand
                (S n) (h_length n) (c := c) (p := p)
                (hc := hc) (hp := hp)
                (h_singular := h_singular)
                (hα := hα) (i := i)
      _ =
        c ^ (1 / p) * α ^ (-(p + 1) / p) *
          (∑' i : ℕ+, h * KernelMoment.integrand p 2 p ((i : ℝ) * h)) := by
            rw [tsum_mul_left]
      _ =
        c ^ (1 / p) * α ^ (-(p + 1) / p) *
          KernelMoment.quadratureSeries p 2 p h := by
            rw [KernelMoment.quadratureSeries_eq_tsum_pnat]
  calc
    expectedObjective μ K Rtikh fTrue η n α
        =
      (∑' i : ℕ+,
        (1 - SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2)) ^ 2 *
          ((S n).generalizedFourierCoefficientSequence (h_length n)
            (fTrue - FilterRegularization.nullspaceComponent (K n) fTrue) i) ^ 2) +
        nullspaceErrorFloor K fTrue n +
        (σ ^ 2 / (n : ℝ)) *
          (∑' i : ℕ+,
            SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2) ^ 2 /
              ((S n).singularValueSequence (h_length n) i ^ 2)) := by
            simpa using h_decomposition
    _ =
      nullspaceErrorFloor K fTrue n +
        (∑' i : ℕ+,
        (1 - SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2)) ^ 2 *
          ((S n).generalizedFourierCoefficientSequence (h_length n)
              (fTrue - FilterRegularization.nullspaceComponent (K n) fTrue) i) ^ 2) +
        (σ ^ 2 / (n : ℝ)) *
          (∑' i : ℕ+,
            SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2) ^ 2 /
              ((S n).singularValueSequence (h_length n) i ^ 2)) := by
            ring
    _ =
      nullspaceErrorFloor K fTrue n +
        b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          KernelMoment.quadratureSeries p 2 (2 * p - q) h +
        (σ ^ 2 / (n : ℝ)) *
          (c ^ (1 / p) * α ^ (-(p + 1) / p) *
            KernelMoment.quadratureSeries p 2 p h) := by
            rw [hbias, hvariance]
    _ =
      nullspaceErrorFloor K fTrue n +
        b * c ^ (-(q - 1) / p) * α ^ ((q - 1) / p) *
          KernelMoment.quadratureSeries p 2 (2 * p - q) ((α / c) ^ (1 / p)) +
        (σ ^ 2 / (n : ℝ)) * c ^ (1 / p) * α ^ (-(p + 1) / p) *
          KernelMoment.quadratureSeries p 2 p ((α / c) ^ (1 / p)) := by
            simp [h, mul_assoc, mul_left_comm, mul_comm]

/-- An eventual spectral error decomposition with variance scaling `σ²/n`
and exact power laws for the squared coefficients and singular values gives
an exact power-risk model on positive parameters. -/
lemma hasPowerRiskModel_of_spectralDecomposition
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_singular : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourier : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay
      (h_length n) fTrue b q)
    (h_decomposition : ∀ᶠ n in Filter.atTop, ∀ α, 0 < α →
      expectedObjective μ K Rtikh fTrue η n α =
        (∑' i : ℕ+, (1 - SpectralFilter.tikhonov α
          ((S n).singularValueSequence (h_length n) i ^ 2)) ^ 2 *
          ((S n).generalizedFourierCoefficientSequence (h_length n)
            (fTrue - FilterRegularization.nullspaceComponent (K n) fTrue) i) ^ 2) +
        nullspaceErrorFloor K fTrue n +
        (σ ^ 2 / (n : ℝ)) * ∑' i : ℕ+,
          SpectralFilter.tikhonov α ((S n).singularValueSequence (h_length n) i ^ 2) ^ 2 /
            ((S n).singularValueSequence (h_length n) i ^ 2)) :
    PowerRisk.HasPowerRiskModel (expectedObjective μ K Rtikh fTrue η)
      (nullspaceErrorFloor K fTrue) b c p q σ := by
  filter_upwards [h_decomposition] with n hn
  intro α hα
  have hαd (i : ℕ+) : 0 < c * (i : ℝ) ^ (-p) + α := by
    have hi : 0 < (i : ℝ) := by exact_mod_cast i.2
    positivity
  have hbias :
      (∑' i : ℕ+, (1 - SpectralFilter.tikhonov α
          ((S n).singularValueSequence (h_length n) i ^ 2)) ^ 2 *
          ((S n).generalizedFourierCoefficientSequence (h_length n)
            (fTrue - FilterRegularization.nullspaceComponent (K n) fTrue) i) ^ 2) =
      α ^ 2 * ∑' k : ℕ, PowerRisk.powerSequence b q k /
        (PowerRisk.powerSequence c p k + α) ^ 2 := by
    calc
      _ = ∑' i : ℕ+, α ^ 2 * (b * (i : ℝ) ^ (-q) /
          (c * (i : ℝ) ^ (-p) + α) ^ 2) := by
        apply tsum_congr
        intro i
        rw [(S n).fourierCoeff_sub_nullspaceComponent (h_length n) fTrue i,
          h_fourier n i, h_singular n i]
        unfold SpectralFilter.tikhonov
        field_simp [(hαd i).ne']
        ring
      _ = α ^ 2 * ∑' i : ℕ+, b * (i : ℝ) ^ (-q) /
          (c * (i : ℝ) ^ (-p) + α) ^ 2 := by rw [tsum_mul_left]
      _ = _ := by
        congr 1
        simpa [PowerRisk.powerSequence] using
          (Equiv.pnatEquivNat.tsum_eq (fun k : ℕ ↦
            b * (((k + 1 : ℕ) : ℝ)) ^ (-q) /
              (c * (((k + 1 : ℕ) : ℝ)) ^ (-p) + α) ^ 2))
  have hvariance :
      (∑' i : ℕ+, SpectralFilter.tikhonov α
          ((S n).singularValueSequence (h_length n) i ^ 2) ^ 2 /
          ((S n).singularValueSequence (h_length n) i ^ 2)) =
      SeriesRisk.varianceMoment (PowerRisk.powerSequence c p) 2 α := by
    calc
      _ = ∑' i : ℕ+, c * (i : ℝ) ^ (-p) / (c * (i : ℝ) ^ (-p) + α) ^ 2 := by
        apply tsum_congr
        intro i
        have hi : 0 < (i : ℝ) := by exact_mod_cast i.2
        have h_lam : 0 < c * (i : ℝ) ^ (-p) := by positivity
        rw [h_singular n i]
        unfold SpectralFilter.tikhonov
        field_simp [h_lam.ne', (hαd i).ne']
        ring
      _ = _ := by
        simpa [SeriesRisk.varianceMoment, PowerRisk.powerSequence] using
          (Equiv.pnatEquivNat.tsum_eq (fun k : ℕ ↦
            c * (((k + 1 : ℕ) : ℝ)) ^ (-p) /
              (c * (((k + 1 : ℕ) : ℝ)) ^ (-p) + α) ^ 2))
  rw [hn α hα, hbias, hvariance,
    SeriesRisk.risk_eq_split
      (fun k ↦ show 0 ≤ PowerRisk.powerSequence b q k by dsimp [PowerRisk.powerSequence]; positivity)
      (fun k ↦ show 0 ≤ PowerRisk.powerSequence c p k by dsimp [PowerRisk.powerSequence]; positivity)
      (PowerRisk.summable_powerSequence h_q) (PowerRisk.summable_powerSequence h_p) hα]
  dsimp [PowerRisk.noiseLevel]
  ring

end

end TikhonovEstimation
