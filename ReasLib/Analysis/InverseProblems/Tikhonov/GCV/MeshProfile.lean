/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedGCV.Spectral
public import ReasLib.Analysis.InverseProblems.Tikhonov.PowerLaw
public import ReasLib.Analysis.SpecialFunctions.KernelMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite mesh profiles for Tikhonov generalized cross-validation

Power-law spectra give finite bias, variance, and trace-defect profiles.
Kernel quadratures express these profiles and their positive-mesh derivatives.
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

/-- After imposing the algebraic singular-value law,
the GCV trace denominator is the square of the average mode-profile
complement. -/
lemma normalizedTraceGap_sq_eq_modeProfile
    (h_c : 0 < c) {n : ℕ} {α : ℝ} (h_alpha : 0 < α)
    (h_singularValueSquareDecay :
      ∀ n (i : Fin n.succ),
        s n i ^ 2 = c * ((i.1.succ : ℕ) : ℝ) ^ (-p)) :
    ((((n.succ : ℝ) - ∑ i : Fin n.succ,
        SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2)) /
        (n.succ : ℝ)) ^ 2) =
      ((((1 / (n.succ : ℝ)) *
          ∑ i : Fin n.succ,
            ((((n.succ : ℝ) * α) / c) * ((i.1.succ : ℕ) : ℝ) ^ p) /
              (1 + (((n.succ : ℝ) * α) / c) * ((i.1.succ : ℕ) : ℝ) ^ p)) ^ 2)) := by
  -- First convert the normalized trace gap into an average complement trace.
  rw [normalizedTraceGap_sq_eq_averageComplement_sq]
  -- Then rewrite each complement term by the exact algebraic mode profile.
  congr 1
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [h_singularValueSquareDecay n i]
  simpa using
    Tikhonov.oneSubDiscreteTikhonov_eq_modeProfile (n := n.succ) (p := p) h_c h_alpha
      ⟨i.1.succ, Nat.succ_pos i.1⟩

/-- At positive mesh width `h`, the average complement is one minus the kernel
quadrature of denominator order one and exponent zero divided by `(n+1) * h`. -/
lemma averageComplement_eq_one_sub_kernelMoment
    {n : ℕ} {h p : ℝ} (h_h : 0 < h) :
    (1 / (n.succ : ℝ)) *
        ∑ i : Fin n.succ,
          (((h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) /
            (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p)) =
      1 -
        (1 / (((n.succ : ℝ) * h))) *
          KernelMoment.quadratureSum p 1 0 n.succ h := by
  have h_nsucc_ne : (n.succ : ℝ) ≠ 0 := by
    positivity
  have h_nsucc_h_ne : ((n.succ : ℝ) * h) ≠ 0 := by
    positivity
  have h_pointwise :
      ∀ i : Fin n.succ,
        (((h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) /
            (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p)) =
          1 - 1 / (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) := by
    intro i
    have h_den_ne : 1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p ≠ 0 := by
      positivity
    -- Rewrite each complement term as `1` minus its reciprocal to expose the
    -- average reciprocal sum handled by the quadrature notation.
    field_simp [h_den_ne]
    ring
  have h_average_split :
      (1 / (n.succ : ℝ)) *
          ∑ i : Fin n.succ,
            (((h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) /
              (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p)) =
        1 -
          (1 / (n.succ : ℝ)) *
            ∑ i : Fin n.succ, 1 / (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) := by
    -- Average the pointwise identity from `h_pointwise`.
    rw [Finset.mul_sum]
    simp_rw [h_pointwise]
    rw [show
      (∑ x : Fin n.succ, (1 / (n.succ : ℝ)) * (1 - 1 / (1 + (h ^ p) * ((x.1.succ : ℕ) : ℝ) ^ p))) =
        ∑ x : Fin n.succ,
          ((1 / (n.succ : ℝ)) * 1 -
            (1 / (n.succ : ℝ)) * (1 / (1 + (h ^ p) * ((x.1.succ : ℕ) : ℝ) ^ p))) by
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    have h_unit' : (((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹)) = 1 := by
      have h_one_ne : ((n : ℝ) + 1) ≠ 0 := by
        positivity
      field_simp [h_one_ne]
    rw [← Finset.mul_sum]
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h_unit'
  have h_quadrature :
      (1 / (((n.succ : ℝ) * h))) * KernelMoment.quadratureSum p 1 0 n.succ h =
        (1 / (n.succ : ℝ)) *
          ∑ i : Fin n.succ, 1 / (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) := by
    -- Convert `S_{p,1}^{0}` to the shifted finite sum and simplify the
    -- integrand on the positive grid `((k + 1) * h)`.
    rw [KernelMoment.quadratureSum_eq_sumRangeSeries]
    rw [Finset.mul_sum]
    have h_fin_sum :
        ∑ i : Fin n.succ, 1 / (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) =
          ∑ k ∈ Finset.range n.succ, 1 / (1 + (h ^ p) * ((k + 1 : ℕ) : ℝ) ^ p) := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [h_fin_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk_pos : 0 < (((k + 1 : ℕ) : ℝ) * h) := by
      positivity
    calc
      (1 / (((n.succ : ℝ) * h))) * (h * KernelMoment.integrand p 1 0 (((k + 1 : ℕ) : ℝ) * h))
          = (1 / (n.succ : ℝ)) * KernelMoment.integrand p 1 0 (((k + 1 : ℕ) : ℝ) * h) := by
              field_simp [h_nsucc_h_ne, h_h.ne', h_nsucc_ne]
      _ = (1 / (n.succ : ℝ)) * (1 / (1 + ((((k + 1 : ℕ) : ℝ) * h) ^ p)) ) := by
            rw [KernelMoment.integrand_def, Real.rpow_zero, pow_one, one_div]
      _ = (1 / (n.succ : ℝ)) * (1 / (1 + (h ^ p) * ((k + 1 : ℕ) : ℝ) ^ p)) := by
            congr 2
            rw [Real.mul_rpow (show 0 ≤ (((k + 1 : ℕ) : ℝ)) by positivity) h_h.le]
            ring
  -- Combine the averaged pointwise identity with the quadrature rewrite.
  rw [h_average_split, ← h_quadrature]

/-- The averaged reciprocal-square profile in the GCV
denominator is the `KernelMoment` quadrature sum `S_{p,2}^{0}` at the same
mesh scale. -/
lemma averageReciprocalSq_eq_kernelMoment
    {n : ℕ} {h p : ℝ} (h_h : 0 < h) :
    (1 / (n.succ : ℝ)) *
        ∑ i : Fin n.succ,
          1 / (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) ^ 2 =
      (1 / (((n.succ : ℝ) * h))) *
        KernelMoment.quadratureSum p 2 0 n.succ h := by
  have h_nsucc_ne : (n.succ : ℝ) ≠ 0 := by
    positivity
  have h_nsucc_h_ne : ((n.succ : ℝ) * h) ≠ 0 := by
    positivity
  -- Convert `S_{p,2}^{0}` to the shifted finite sum and simplify the
  -- squared reciprocal profile on the positive grid `((k + 1) * h)`.
  have h_fin_sum :
      ∑ i : Fin n.succ, 1 / (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) ^ 2 =
        ∑ k ∈ Finset.range n.succ, 1 / (1 + (h ^ p) * ((k + 1 : ℕ) : ℝ) ^ p) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
  calc
    (1 / (n.succ : ℝ)) *
        ∑ i : Fin n.succ, 1 / (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) ^ 2
        =
          (1 / (n.succ : ℝ)) *
            ∑ k ∈ Finset.range n.succ, 1 / (1 + (h ^ p) * ((k + 1 : ℕ) : ℝ) ^ p) ^ 2 := by
              exact congrArg (fun z : ℝ ↦ (1 / (n.succ : ℝ)) * z) h_fin_sum
    _ =
          ∑ k ∈ Finset.range n.succ,
            (1 / (n.succ : ℝ)) * (1 / (1 + (h ^ p) * ((k + 1 : ℕ) : ℝ) ^ p) ^ 2) := by
              rw [Finset.mul_sum]
    _ =
          ∑ k ∈ Finset.range n.succ,
            (1 / (((n.succ : ℝ) * h))) *
              (h * KernelMoment.integrand p 2 0 (((k + 1 : ℕ) : ℝ) * h)) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              calc
                (1 / (n.succ : ℝ)) * (1 / (1 + (h ^ p) * ((k + 1 : ℕ) : ℝ) ^ p) ^ 2)
                    = (1 / (n.succ : ℝ)) *
                        KernelMoment.integrand p 2 0 (((k + 1 : ℕ) : ℝ) * h) := by
                          rw [KernelMoment.integrand_def, Real.rpow_zero]
                          congr 2
                          rw [Real.mul_rpow (show 0 ≤ (((k + 1 : ℕ) : ℝ)) by positivity) h_h.le]
                          ring
                _ =
                      (1 / (((n.succ : ℝ) * h))) *
                        (h * KernelMoment.integrand p 2 0 (((k + 1 : ℕ) : ℝ) * h)) := by
                            field_simp [h_nsucc_h_ne, h_h.ne', h_nsucc_ne]
    _ =
          (1 / (((n.succ : ℝ) * h))) *
            KernelMoment.quadratureSum p 2 0 n.succ h := by
              rw [KernelMoment.quadratureSum_eq_sumRangeSeries, Finset.mul_sum]

/-- After imposing the algebraic decay laws, the bias
part of the expected GCV numerator is an exact finite mode-profile sum. -/
lemma expectedObjectiveBias_eq_modeProfileSum
    (h_c : 0 < c) {n : ℕ} {α : ℝ} (h_alpha : 0 < α)
    (h_singularValueSquareDecay :
      ∀ n (i : Fin n.succ),
        s n i ^ 2 = c * ((i.1.succ : ℕ) : ℝ) ^ (-p))
    (h_fourierCoefficientSquareDecay :
      ∀ n (i : Fin n.succ),
        (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 =
          b * ((i.1.succ : ℕ) : ℝ) ^ (-q)) :
    (1 / (n.succ : ℝ)) *
        ∑ i : Fin n.succ,
          (SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2) - 1) ^ 2 *
            s n i ^ 2 * (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 =
      (1 / (n.succ : ℝ)) *
        ∑ k ∈ Finset.range n.succ,
          (b * (((n.succ : ℝ) * α) ^ 2) / c) *
            (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
              (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2 := by
  -- Convert the finite `Fin` sum to a `range` sum, then rewrite each summand
  -- through the exact algebraic mode profile.
  have h_range :
      (∑ i : Fin n.succ,
          (fun k : ℕ ↦
            (b * (((n.succ : ℝ) * α) ^ 2) / c) *
              (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
                (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2) i) =
        ∑ k ∈ Finset.range n.succ,
          (b * (((n.succ : ℝ) * α) ^ 2) / c) *
            (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
              (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2 := by
    simpa using
      (Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦
          (b * (((n.succ : ℝ) * α) ^ 2) / c) *
            (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
              (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2)
        n.succ)
  have h_sum :
      ∑ i : Fin n.succ,
        (SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2) - 1) ^ 2 *
          s n i ^ 2 * (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 =
        ∑ i : Fin n.succ,
          (fun k : ℕ ↦
            (b * (((n.succ : ℝ) * α) ^ 2) / c) *
              (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
                (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2) i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    -- The decay hypotheses put the spectral bias summand into the rational
    -- profile used later by the quadrature analysis.
    rw [h_singularValueSquareDecay n i, h_fourierCoefficientSquareDecay n i]
    simpa using
      (Tikhonov.discreteTikhonov_sub_one_sq_mul_decay_powerLaw
        (n := n.succ) (α := α) (b := b) (c := c) (p := p) (q := q)
        h_c h_alpha ⟨i.1.succ, Nat.succ_pos i.1⟩)
  calc
    (1 / (n.succ : ℝ)) *
        ∑ i : Fin n.succ,
          (SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2) - 1) ^ 2 *
            s n i ^ 2 * (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2
        =
          (1 / (n.succ : ℝ)) *
            ∑ i : Fin n.succ,
              (fun k : ℕ ↦
                (b * (((n.succ : ℝ) * α) ^ 2) / c) *
                  (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
                    (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2) i := by
              exact congrArg (fun z : ℝ ↦ (1 / (n.succ : ℝ)) * z) h_sum
    _ =
          (1 / (n.succ : ℝ)) *
            ∑ k ∈ Finset.range n.succ,
              (b * (((n.succ : ℝ) * α) ^ 2) / c) *
                (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
                  (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2 := by
            rw [h_range]

/-- After imposing the algebraic singular-value law,
the variance part of the expected GCV numerator is an exact finite
mode-profile sum. -/
lemma expectedObjectiveVariance_eq_modeProfileSum
    (h_c : 0 < c) {n : ℕ} {α : ℝ} (h_alpha : 0 < α)
    (h_singularValueSquareDecay :
      ∀ n (i : Fin n.succ),
        s n i ^ 2 = c * ((i.1.succ : ℕ) : ℝ) ^ (-p)) :
    (σ ^ 2 / (n.succ : ℝ)) *
        ∑ i : Fin n.succ,
          (SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2) - 1) ^ 2 =
      (σ ^ 2 / (n.succ : ℝ)) *
        ∑ k ∈ Finset.range n.succ,
          ((((n.succ : ℝ) * α) / c) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
            (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2 := by
  -- The variance-side summand uses the same `range` indexing and exact filter
  -- profile, but without the source-condition decay factor.
  have h_range :
      (∑ i : Fin n.succ,
          (fun k : ℕ ↦
            ((((n.succ : ℝ) * α) / c) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
              (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2) i) =
        ∑ k ∈ Finset.range n.succ,
          ((((n.succ : ℝ) * α) / c) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
            (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2 := by
    simpa using
      (Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦
          ((((n.succ : ℝ) * α) / c) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
            (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2)
        n.succ)
  have h_sum :
      ∑ i : Fin n.succ,
        (SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2) - 1) ^ 2 =
        ∑ i : Fin n.succ,
          (fun k : ℕ ↦
            ((((n.succ : ℝ) * α) / c) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
              (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2) i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    -- Rewrite the discrete Tikhonov deviation on the algebraic singular-value
    -- grid to the exact rational mode profile.
    rw [h_singularValueSquareDecay n i]
    simpa using
      (Tikhonov.discreteTikhonov_sub_one_sq_powerLaw
        (n := n.succ) (α := α) (c := c) (p := p) h_c h_alpha
        ⟨i.1.succ, Nat.succ_pos i.1⟩)
  calc
    (σ ^ 2 / (n.succ : ℝ)) *
        ∑ i : Fin n.succ,
          (SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2) - 1) ^ 2
        =
          (σ ^ 2 / (n.succ : ℝ)) *
            ∑ i : Fin n.succ,
              (fun k : ℕ ↦
                ((((n.succ : ℝ) * α) / c) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
                  (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2) i := by
              exact congrArg (fun z : ℝ ↦ (σ ^ 2 / (n.succ : ℝ)) * z) h_sum
    _ =
          (σ ^ 2 / (n.succ : ℝ)) *
            ∑ k ∈ Finset.range n.succ,
              ((((n.succ : ℝ) * α) / c) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
                (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2 := by
            rw [h_range]

/-- The expected GCV denominator equals the square of
`1` minus the kernel-moment trace defect at the scaled mesh
`(((n.succ : ℝ) * α) / c) ^ (1 / p)`. -/
lemma expectedObjectiveDenominator_eq_kernelMomentDefect
    (h_c : 0 < c) (h_p : 1 < p) {n : ℕ} {α : ℝ} (h_alpha : 0 < α)
    (h_singularValueSquareDecay :
      ∀ n (i : Fin n.succ),
        s n i ^ 2 = c * ((i.1.succ : ℕ) : ℝ) ^ (-p)) :
    ((((n.succ : ℝ) - ∑ i : Fin n.succ,
        SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2)) /
        (n.succ : ℝ)) ^ 2) =
      (1 -
          (1 / (((n.succ : ℝ) * ((((n.succ : ℝ) * α) / c) ^ (1 / p)))) *
            KernelMoment.quadratureSum p 1 0 n.succ
              ((((n.succ : ℝ) * α) / c) ^ (1 / p)))) ^ 2 := by
  let h : ℝ := ((((n.succ : ℝ) * α) / c)) ^ (1 / p)
  have h_hpos : 0 < h := by
    -- The scaled mesh is positive because `α`, `c`, and `n.succ` are all positive.
    dsimp [h]
    positivity
  have h_hp : h ^ p = (((n.succ : ℝ) * α) / c) := by
    -- By construction, `h` is the positive `p`-th root of the Tikhonov mode scale.
    dsimp [h]
    have hscale_pos : 0 < (((n.succ : ℝ) * α) / c) := by
      positivity
    have hp_ne : p ≠ 0 := by
      linarith
    calc
      ((((n.succ : ℝ) * α) / c) ^ (1 / p)) ^ p
          = (((n.succ : ℝ) * α) / c) ^ ((1 / p) * p) := by
              rw [Real.rpow_mul hscale_pos.le (1 / p) p]
      _ = (((n.succ : ℝ) * α) / c) ^ (1 : ℝ) := by
            congr 1
            field_simp [hp_ne]
      _ = (((n.succ : ℝ) * α) / c) := by
            rw [Real.rpow_one]
  have h_average' :
      (1 / (n.succ : ℝ)) *
          ∑ i : Fin n.succ,
            ((h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) /
              (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) =
        1 -
          (1 / (((n.succ : ℝ) * h))) *
            KernelMoment.quadratureSum p 1 0 n.succ h := by
    -- Rewrite the average complement trace through the kernel-moment notation.
    exact averageComplement_eq_one_sub_kernelMoment (n := n) (p := p) (h := h) h_hpos
  have h_average :
      (1 / (n.succ : ℝ)) *
          ∑ i : Fin n.succ,
            ((((n.succ : ℝ) * α) / c) * ((i.1.succ : ℕ) : ℝ) ^ p) /
              (1 + (((n.succ : ℝ) * α) / c) * ((i.1.succ : ℕ) : ℝ) ^ p) =
        1 -
          (1 / (((n.succ : ℝ) * h))) *
            KernelMoment.quadratureSum p 1 0 n.succ h := by
    -- Substitute the explicit scale `h ^ p = ((n.succ : ℝ) * α) / c`.
    simpa [h_hp] using h_average'
  -- Combine the exact trace-gap profile with the averaged kernel-moment defect.
  calc
    ((((n.succ : ℝ) - ∑ i : Fin n.succ,
        SpectralFilter.discreteTikhonov n.succ α (s n i ^ 2)) /
        (n.succ : ℝ)) ^ 2)
        =
          ((((1 / (n.succ : ℝ)) *
              ∑ i : Fin n.succ,
                ((((n.succ : ℝ) * α) / c) * ((i.1.succ : ℕ) : ℝ) ^ p) /
                  (1 + (((n.succ : ℝ) * α) / c) * ((i.1.succ : ℕ) : ℝ) ^ p)) ^ 2)) := by
            simpa using
              (normalizedTraceGap_sq_eq_modeProfile
                (s := s) (c := c) (p := p) h_c (n := n) (α := α) h_alpha
                h_singularValueSquareDecay)
    _ = (1 - (1 / (((n.succ : ℝ) * h))) *
          KernelMoment.quadratureSum p 1 0 n.succ h) ^ 2 := by
          rw [h_average]
    _ =
          (1 -
            (1 / (((n.succ : ℝ) * ((((n.succ : ℝ) * α) / c) ^ (1 / p)))) *
              KernelMoment.quadratureSum p 1 0 n.succ
                ((((n.succ : ℝ) * α) / c) ^ (1 / p)))) ^ 2 := by
          rfl

/-- The expected GCV objective has an exact
finite-mode quotient formula once the spectral numerator and denominator are
rewritten through the algebraic mode profiles. -/
lemma expectedObjective_eq_modeProfileQuotient
    (h_c : 0 < c) (h_p : 1 < p) {n : ℕ} {α : ℝ} (h_alpha : 0 < α)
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
          b * ((i.1.succ : ℕ) : ℝ) ^ (-q)) :
    expectedObjective μ K R fTrue η n α =
      ((1 / (n.succ : ℝ)) *
          ∑ k ∈ Finset.range n.succ,
            (b * (((n.succ : ℝ) * α) ^ 2) / c) *
              (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
                (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2 +
        (σ ^ 2 / (n.succ : ℝ)) *
          ∑ k ∈ Finset.range n.succ,
            ((((n.succ : ℝ) * α) / c) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
              (1 + (((n.succ : ℝ) * α) / c) * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2) /
        ((1 -
          (1 / (((n.succ : ℝ) * ((((n.succ : ℝ) * α) / c) ^ (1 / p)))) *
            KernelMoment.quadratureSum p 1 0 n.succ
              ((((n.succ : ℝ) * α) / c) ^ (1 / p)))) ^ 2) := by
  -- Rewrite the full expected GCV objective into its exact spectral quotient,
  -- then convert each piece to the algebraic mode-profile normal form.
  rw [expectedObjective_eq_spectralQuotient
    (μ := μ) (K := K) (U := U) (V := V) (s := s) (R := R)
    (fTrue := fTrue) (η := η) (σ := σ) h_white h_svd h_tikhonov n α]
  rw [expectedObjectiveBias_eq_modeProfileSum
    (V := V) (s := s) (fTrue := fTrue) (b := b) (c := c) (p := p) (q := q)
    h_c h_alpha h_singularValueSquareDecay h_fourierCoefficientSquareDecay]
  rw [expectedObjectiveVariance_eq_modeProfileSum
    (s := s) (c := c) (p := p) (σ := σ)
    h_c h_alpha h_singularValueSquareDecay]
  rw [expectedObjectiveDenominator_eq_kernelMomentDefect
    (s := s) (c := c) (p := p) h_c h_p h_alpha h_singularValueSquareDecay]

/-- The mesh-only denominator defect used by the
`h`-variable quotient route. -/
abbrev meshProfileDefect
    (p : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  1 -
    (1 / (((n.succ : ℝ) * h))) *
      KernelMoment.quadratureSum p 1 0 n.succ h

/-- The bias-side numerator written entirely in the
mesh variable `h`. -/
abbrev meshProfileBias
    (b c p q : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (1 / (n.succ : ℝ)) *
    ∑ k ∈ Finset.range n.succ,
      (b * c * h ^ (2 * p)) *
        (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
          (1 + h ^ p * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2

/-- The variance-side numerator written entirely in
the mesh variable `h`. -/
abbrev meshProfileVariance
    (p σ : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (σ ^ 2 / (n.succ : ℝ)) *
    ∑ k ∈ Finset.range n.succ,
      (h ^ (2 * p) * (((k + 1 : ℕ) : ℝ) ^ (2 * p))) /
        (1 + h ^ p * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2

/-- The exact scaled expected-GCV quotient expressed
only through the mesh variable `h`. -/
abbrev meshProfileQuotient
    (b c p q σ : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (meshProfileBias b c p q n h + meshProfileVariance p σ n h) /
    (meshProfileDefect p n h) ^ 2

/-- At positive mesh scale `h`, the bias-side
mesh profile is a fixed power prefactor times a finite sum of
`KernelMoment.integrand`. -/
lemma meshProfileBias_eq_integrandSum
    (b c p q : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    meshProfileBias b c p q n h =
      (b * c * h ^ (p + q) / (n.succ : ℝ)) *
        ∑ k ∈ Finset.range n.succ,
          KernelMoment.integrand p 2 (p - q) (((k + 1 : ℕ) : ℝ) * h) := by
  -- Rewrite the bias-side mode profile in the same `KernelMoment.integrand`
  -- spelling used by the asymptotic quadrature API.
  rw [meshProfileBias]
  calc
    (1 / (n.succ : ℝ)) *
        ∑ k ∈ Finset.range n.succ,
          b * c * h ^ (2 * p) * (((k + 1 : ℕ) : ℝ) ^ (p - q)) /
            (1 + h ^ p * (((k + 1 : ℕ) : ℝ) ^ p)) ^ 2
        =
      (1 / (n.succ : ℝ)) *
        ((b * c * h ^ (p + q)) *
          ∑ k ∈ Finset.range n.succ,
            KernelMoment.integrand p 2 (p - q) (((k + 1 : ℕ) : ℝ) * h)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro k hk
          have hk_nonneg : 0 ≤ (((k + 1 : ℕ) : ℝ)) := by
            positivity
          have hmul_s :
              ((((k + 1 : ℕ) : ℝ) * h) ^ (p - q)) =
                (((k + 1 : ℕ) : ℝ) ^ (p - q)) * h ^ (p - q) := by
            rw [Real.mul_rpow hk_nonneg h_h.le]
          have hmul_p :
              ((((k + 1 : ℕ) : ℝ) * h) ^ p) =
                (((k + 1 : ℕ) : ℝ) ^ p) * h ^ p := by
            rw [Real.mul_rpow hk_nonneg h_h.le]
          -- Match the pointwise mode profile with the kernel integrand.
          rw [KernelMoment.integrand_def, hmul_s, hmul_p]
          have hpow :
              h ^ (2 * p) = h ^ (p + q) * h ^ (p - q) := by
            rw [← Real.rpow_add h_h]
            congr 1
            ring
          rw [hpow]
          ring
    _ =
      (b * c * h ^ (p + q) / (n.succ : ℝ)) *
        ∑ k ∈ Finset.range n.succ,
          KernelMoment.integrand p 2 (p - q) (((k + 1 : ℕ) : ℝ) * h) := by
            ring

/-- At positive mesh scale `h`, the variance-side
mesh profile is a finite sum of `KernelMoment.integrand` with exponent `2p`. -/
lemma meshProfileVariance_eq_integrandSum
    (p σ : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    meshProfileVariance p σ n h =
      (σ ^ 2 / (n.succ : ℝ)) *
        ∑ k ∈ Finset.range n.succ,
          KernelMoment.integrand p 2 (2 * p) (((k + 1 : ℕ) : ℝ) * h) := by
  -- Rewrite the variance profile into the same integrand language used by the
  rw [meshProfileVariance]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hk_nonneg : 0 ≤ (((k + 1 : ℕ) : ℝ)) := by
    positivity
  have hmul_two_p :
      ((((k + 1 : ℕ) : ℝ) * h) ^ (2 * p)) =
        (((k + 1 : ℕ) : ℝ) ^ (2 * p)) * h ^ (2 * p) := by
    rw [Real.mul_rpow hk_nonneg h_h.le]
  have hmul_p :
      ((((k + 1 : ℕ) : ℝ) * h) ^ p) =
        (((k + 1 : ℕ) : ℝ) ^ p) * h ^ p := by
    rw [Real.mul_rpow hk_nonneg h_h.le]
  -- Normalize the shifted mesh profile pointwise.
  rw [KernelMoment.integrand_def, hmul_two_p, hmul_p]
  ring

/-- The defect profile is `1` minus the average of
the `KernelMoment.integrand` terms with `(j, s) = (1, 0)`. -/
lemma meshProfileDefect_eq_one_sub_integrandSum
    (p : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    meshProfileDefect p n h =
      1 - (1 / (n.succ : ℝ)) *
        ∑ k ∈ Finset.range n.succ,
          KernelMoment.integrand p 1 0 (((k + 1 : ℕ) : ℝ) * h) := by
  have h_nsucc_ne : (n.succ : ℝ) ≠ 0 := by
    positivity
  have h_nsucc_h_ne : ((n.succ : ℝ) * h) ≠ 0 := by
    positivity
  -- Expand the quadrature sum once, then cancel the common `h` factor in
  -- front of each integrand term.
  rw [meshProfileDefect, KernelMoment.quadratureSum_eq_sumRangeSeries]
  rw [Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  field_simp [h_nsucc_ne, h_h.ne', h_nsucc_h_ne]

/-- The mesh-profile defect is strictly positive at
every positive mesh scale. -/
lemma meshProfileDefect_pos
    (p : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    0 < meshProfileDefect p n h := by
  let term : Fin n.succ → ℝ := fun i ↦
    (((h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p) /
      (1 + (h ^ p) * ((i.1.succ : ℕ) : ℝ) ^ p))
  have h_eq :
      meshProfileDefect p n h =
        (1 / (n.succ : ℝ)) *
          ∑ i : Fin n.succ, term i := by
    -- Reuse the earlier average-complement identity as the positivity normal form.
    simpa [meshProfileDefect, term] using
      (averageComplement_eq_one_sub_kernelMoment (n := n) (p := p) (h := h) h_h).symm
  have hterm_zero_pos : 0 < term 0 := by
    -- The first averaged complement term is already strictly positive.
    dsimp [term]
    positivity
  have hsum_ge : term 0 ≤ ∑ i : Fin n.succ, term i := by
    -- One positive term is bounded by the whole nonnegative finite sum.
    exact
      Finset.single_le_sum
        (fun i hi ↦ by
          show 0 ≤ term i
          dsimp [term]
          positivity)
        (by
          simp : (0 : Fin n.succ) ∈ (Finset.univ : Finset (Fin n.succ)))
  have hsum_pos : 0 < ∑ i : Fin n.succ, term i := by
    -- Positivity of one explicit term propagates to the whole average sum.
    exact lt_of_lt_of_le hterm_zero_pos hsum_ge
  have havg_pos : 0 < (1 / (n.succ : ℝ)) * ∑ i : Fin n.succ, term i := by
    -- The averaging coefficient over `Fin n.succ` is positive.
    exact mul_pos (by positivity) hsum_pos
  rw [h_eq]
  exact havg_pos

/-- The `j = 2` and `j = 3` kernel profiles satisfy
the one-step cancellation used in the bias and variance derivative formulas. -/
private lemma integrand_two_sub_three_eq_three
    {p s u : ℝ} (h_u : 0 < u) :
    KernelMoment.integrand p 2 s u -
        KernelMoment.integrand p 3 (s + p) u =
      KernelMoment.integrand p 3 s u := by
  have hden : 1 + u ^ p ≠ 0 := by
    positivity
  have hpow : u ^ (s + p) = u ^ s * u ^ p := by
    rw [← Real.rpow_add h_u]
  -- Clear the common denominator `(1 + u^p)^3` and collapse the numerator.
  rw [KernelMoment.integrand_def, KernelMoment.integrand_def, KernelMoment.integrand_def]
  field_simp [hden]
  rw [hpow]
  ring

/-- Summing the pointwise `j = 2` versus `j = 3`
cancellation yields the corresponding quadrature identity. -/
private lemma quadratureSum_two_sub_three_eq_three
    (p s : ℝ) (m : ℕ) {h : ℝ} (h_h : 0 < h) :
    KernelMoment.quadratureSum p 2 s m h -
        KernelMoment.quadratureSum p 3 (s + p) m h =
      KernelMoment.quadratureSum p 3 s m h := by
  -- Rewrite all three quadrature sums in the same finite-sum spelling before
  -- applying the pointwise integrand identity.
  rw [KernelMoment.quadratureSum_eq_sumRangeSeries, KernelMoment.quadratureSum_eq_sumRangeSeries,
    KernelMoment.quadratureSum_eq_sumRangeSeries]
  calc
    ∑ k ∈ Finset.range m,
        h * KernelMoment.integrand p 2 s (((k + 1 : ℕ) : ℝ) * h) -
        ∑ k ∈ Finset.range m,
          h * KernelMoment.integrand p 3 (s + p) (((k + 1 : ℕ) : ℝ) * h)
        =
          ∑ k ∈ Finset.range m,
            (h * KernelMoment.integrand p 2 s (((k + 1 : ℕ) : ℝ) * h) -
              h * KernelMoment.integrand p 3 (s + p) (((k + 1 : ℕ) : ℝ) * h)) := by
            rw [← Finset.sum_sub_distrib]
    _ =
          ∑ k ∈ Finset.range m,
            h * KernelMoment.integrand p 3 s (((k + 1 : ℕ) : ℝ) * h) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              have hk_pos : 0 < (((k + 1 : ℕ) : ℝ) * h) := by
                positivity
              calc
                h * KernelMoment.integrand p 2 s (((k + 1 : ℕ) : ℝ) * h) -
                    h * KernelMoment.integrand p 3 (s + p) (((k + 1 : ℕ) : ℝ) * h)
                    =
                      h *
                        (KernelMoment.integrand p 2 s (((k + 1 : ℕ) : ℝ) * h) -
                          KernelMoment.integrand p 3 (s + p) (((k + 1 : ℕ) : ℝ) * h)) := by
                            ring
                _ =
                      h * KernelMoment.integrand p 3 s (((k + 1 : ℕ) : ℝ) * h) := by
                            rw [integrand_two_sub_three_eq_three
                              (p := p) (s := s) (u := (((k + 1 : ℕ) : ℝ) * h)) hk_pos]

/-- The bias-side raw derivative of
`h^r * Q(2, s)` collapses to the clean `Q(3, s)` normal form once the
quadrature cancellation is used. -/
private lemma quadraturePowMul_rawDeriv_eq
    {p r s h : ℝ} {m : ℕ} (h_h : 0 < h) (h_relation : r + s + 1 = 2 * p) :
    r * h ^ (r - 1) * KernelMoment.quadratureSum p 2 s m h +
        h ^ r *
          ((((s + 1) * KernelMoment.quadratureSum p 2 s m h) -
              (2 * p) * KernelMoment.quadratureSum p 3 (s + p) m h) / h) =
      (2 * p) * h ^ (r - 1) * KernelMoment.quadratureSum p 3 s m h := by
  let Q2 := KernelMoment.quadratureSum p 2 s m h
  let Q3 := KernelMoment.quadratureSum p 3 (s + p) m h
  have h_div : h ^ r / h = h ^ (r - 1) := by
    calc
      h ^ r / h = h ^ r * h⁻¹ := by rw [div_eq_mul_inv]
      _ = h ^ (r + -1) := by
            rw [← Real.rpow_neg_one h, ← Real.rpow_add h_h]
      _ = h ^ (r - 1) := by
            congr 1
  -- Pull the common factor `h^(r-1)` out of the raw product derivative first.
  calc
    r * h ^ (r - 1) * Q2 + h ^ r * ((((s + 1) * Q2) - (2 * p) * Q3) / h)
        = r * h ^ (r - 1) * Q2 + (h ^ r / h) * (((s + 1) * Q2) - (2 * p) * Q3) := by
            congr 1
            ring
    _ =
        r * h ^ (r - 1) * Q2 + h ^ (r - 1) * (((s + 1) * Q2) - (2 * p) * Q3) := by
          rw [h_div]
    _ =
        h ^ (r - 1) * (r * Q2 + (((s + 1) * Q2) - (2 * p) * Q3)) := by
          ring
    _ =
        h ^ (r - 1) * (((r + s + 1) * Q2) - (2 * p) * Q3) := by
          ring
    _ = h ^ (r - 1) * (((2 * p) * Q2) - (2 * p) * Q3) := by
          rw [h_relation]
    _ =
        h ^ (r - 1) * ((2 * p) *
          (KernelMoment.quadratureSum p 2 s m h -
            KernelMoment.quadratureSum p 3 (s + p) m h)) := by
          dsimp [Q2, Q3]
          ring
    _ =
        h ^ (r - 1) * ((2 * p) * KernelMoment.quadratureSum p 3 s m h) := by
          rw [quadratureSum_two_sub_three_eq_three (p := p) (s := s) (m := m) h_h]
    _ = (2 * p) * h ^ (r - 1) * KernelMoment.quadratureSum p 3 s m h := by
          ring

/-- The raw quotient-rule derivative of `Q(j, s, h) / h`
has the stable numerator shape used in the variance and defect derivatives. -/
private lemma quadratureQuotientRawDeriv_eq
    {p s h : ℝ} {j m : ℕ} (h_h : 0 < h) :
    ((((((s + 1) * KernelMoment.quadratureSum p j s m h) -
            ((j : ℝ) * p) * KernelMoment.quadratureSum p (j + 1) (s + p) m h) / h) *
          h -
        KernelMoment.quadratureSum p j s m h) / h ^ 2) =
      (s * KernelMoment.quadratureSum p j s m h -
          ((j : ℝ) * p) * KernelMoment.quadratureSum p (j + 1) (s + p) m h) /
        h ^ 2 := by
  have h_hsq_ne : h ^ 2 ≠ 0 := by
    positivity
  -- Clear the stable denominator `h^2` once and simplify the remaining linear
  -- numerator exactly.
  field_simp [h_h.ne', h_hsq_ne]
  ring

/-- The bias mesh profile is a fixed prefactor times
the quadrature family `Q(2, p - q)`. -/
lemma meshProfileBias_eq_quadratureSum
    (b c p q : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    meshProfileBias b c p q n h =
      (b * c * h ^ (p + q - 1) / (n.succ : ℝ)) *
        KernelMoment.quadratureSum p 2 (p - q) n.succ h := by
  have h_sum :
      ∑ k ∈ Finset.range n.succ,
        KernelMoment.integrand p 2 (p - q) (((k + 1 : ℕ) : ℝ) * h) =
          KernelMoment.quadratureSum p 2 (p - q) n.succ h / h :=
    KernelMoment.sumRangeIntegrand_eq_quadratureSum_div
      (p := p) (j := 2) (s := p - q) (m := n.succ) h_h
  have hpow :
      h ^ (p + q) / h = h ^ (p + q - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one h, ← Real.rpow_add h_h]
    congr 1
  -- Replace the raw integrand sum by the normalized quadrature sum.
  rw [meshProfileBias_eq_integrandSum (b := b) (c := c) (p := p) (q := q) (n := n) h_h]
  rw [h_sum]
  calc
    (b * c * h ^ (p + q) / (n.succ : ℝ)) *
        (KernelMoment.quadratureSum p 2 (p - q) n.succ h / h)
        =
          (b * c / (n.succ : ℝ)) *
            (h ^ (p + q) / h) *
              KernelMoment.quadratureSum p 2 (p - q) n.succ h := by
                ring
    _ =
          (b * c / (n.succ : ℝ)) *
            h ^ (p + q - 1) *
              KernelMoment.quadratureSum p 2 (p - q) n.succ h := by
                rw [hpow]
    _ =
          (b * c * h ^ (p + q - 1) / (n.succ : ℝ)) *
            KernelMoment.quadratureSum p 2 (p - q) n.succ h := by
                ring

/-- The variance mesh profile is the kernel
quadrature family `Q(2, 2p)` with the explicit prefactor `σ² / (n h)`. -/
lemma meshProfileVariance_eq_quadratureSum
    (p σ : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    meshProfileVariance p σ n h =
      (σ ^ 2 / ((n.succ : ℝ) * h)) *
        KernelMoment.quadratureSum p 2 (2 * p) n.succ h := by
  have h_sum :
      ∑ k ∈ Finset.range n.succ,
        KernelMoment.integrand p 2 (2 * p) (((k + 1 : ℕ) : ℝ) * h) =
          KernelMoment.quadratureSum p 2 (2 * p) n.succ h / h :=
    KernelMoment.sumRangeIntegrand_eq_quadratureSum_div
      (p := p) (j := 2) (s := 2 * p) (m := n.succ) h_h
  have h_nsucc_ne : (n.succ : ℝ) ≠ 0 := by
    positivity
  -- Rewrite the raw integrand sum using the same quadrature normalization.
  rw [meshProfileVariance_eq_integrandSum (p := p) (σ := σ) (n := n) h_h]
  rw [h_sum]
  field_simp [h_h.ne', h_nsucc_ne]

/-- Dividing a positive real power by the base point
lowers the exponent by one. -/
private lemma rpow_div_self_of_pos
    {h a : ℝ} (h_h : 0 < h) :
    h ^ a / h = h ^ (a - 1) := by
  calc
    h ^ a / h = h ^ a * h⁻¹ := by
      rw [div_eq_mul_inv]
    _ = h ^ (a + -1) := by
          rw [← Real.rpow_neg_one h, ← Real.rpow_add h_h]
    _ = h ^ (a - 1) := by
          congr 1

/-- Near a positive mesh scale, the bias profile
agrees with the quadrature normal form used in the derivative computation. -/
private lemma meshProfileBias_eventuallyEq_quadratureForm
    (b c p q : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    (fun u : ℝ ↦ meshProfileBias b c p q n u) =ᶠ[nhds h]
      (fun u : ℝ ↦
        (b * c / (n.succ : ℝ)) *
          (u ^ (p + q - 1) *
            KernelMoment.quadratureSum p 2 (p - q) n.succ u)) := by
  have h_positive : Set.Ioi (0 : ℝ) ∈ nhds h := isOpen_Ioi.mem_nhds h_h
  -- Rewrite the bias profile on the positive side where the quadrature API applies.
  filter_upwards [h_positive] with u hu
  rw [meshProfileBias_eq_quadratureSum (b := b) (c := c) (p := p) (q := q) (n := n) hu]
  ring

/-- Near a positive mesh scale, the variance profile
agrees with the quotient `Q(2, 2p) / h` used in the derivative computation. -/
private lemma meshProfileVariance_eventuallyEq_quadratureForm
    (p σ : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    (fun u : ℝ ↦ meshProfileVariance p σ n u) =ᶠ[nhds h]
      (fun u : ℝ ↦
        (σ ^ 2 / (n.succ : ℝ)) *
          (KernelMoment.quadratureSum p 2 (2 * p) n.succ u / u)) := by
  have h_positive : Set.Ioi (0 : ℝ) ∈ nhds h := isOpen_Ioi.mem_nhds h_h
  -- Rewrite the variance profile on the positive side where the quadrature API applies.
  filter_upwards [h_positive] with u hu
  rw [meshProfileVariance_eq_quadratureSum (p := p) (σ := σ) (n := n) hu]
  field_simp [(show 0 < u from hu).ne']

/-- Near a positive mesh scale, the defect profile
agrees with the quotient `1 - Q(1, 0) / ((n + 1) h)` used in the derivative
computation. -/
private lemma meshProfileDefect_eventuallyEq_quotientForm
    (p : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    (fun u : ℝ ↦ meshProfileDefect p n u) =ᶠ[nhds h]
      (fun u : ℝ ↦
        1 - (1 / (n.succ : ℝ)) *
          (KernelMoment.quadratureSum p 1 0 n.succ u / u)) := by
  have h_positive : Set.Ioi (0 : ℝ) ∈ nhds h := isOpen_Ioi.mem_nhds h_h
  -- Rewrite the defect profile on the positive side where the denominator quotient is defined.
  filter_upwards [h_positive] with u hu
  rw [meshProfileDefect]
  field_simp [(show 0 < u from hu).ne']

/-- Differentiating the bias mesh profile at positive
mesh scale produces the clean `Q(3, p - q)` formula. -/
lemma meshProfileBias_hasDerivAt_pos
    (b c p q : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    HasDerivAt
      (fun u : ℝ ↦ meshProfileBias b c p q n u)
      ((2 * p * b * c / (n.succ : ℝ)) * h ^ (p + q - 2) *
        KernelMoment.quadratureSum p 3 (p - q) n.succ h)
      h := by
  have h_eventually :=
    meshProfileBias_eventuallyEq_quadratureForm
      (b := b) (c := c) (p := p) (q := q) (n := n) h_h
  refine (Filter.EventuallyEq.hasDerivAt_iff h_eventually).2 ?_
  have hpow :
      HasDerivAt
        (fun u : ℝ ↦ u ^ (p + q - 1))
        ((p + q - 1) * h ^ (p + q - 2))
        h := by
    -- Differentiate the explicit power factor before combining it with the
    -- quadrature recurrence.
    convert (Real.hasDerivAt_rpow_const (x := h) (p := p + q - 1) (Or.inl h_h.ne')) using 1
    ring
  have hquad :=
    KernelMoment.quadratureSum_hasDerivAt_pos
      (p := p) (j := 2) (s := p - q) (m := n.succ) h_h
  have h_prod :
      HasDerivAt
        (fun u : ℝ ↦
          (b * c / (n.succ : ℝ)) *
            (u ^ (p + q - 1) *
              KernelMoment.quadratureSum p 2 (p - q) n.succ u))
        ((b * c / (n.succ : ℝ)) *
          (((p + q - 1) * h ^ (p + q - 2) *
                KernelMoment.quadratureSum p 2 (p - q) n.succ h) +
            h ^ (p + q - 1) *
              ((((p - q + 1) * KernelMoment.quadratureSum p 2 (p - q) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((p - q) + p) n.succ h) / h)))
        h := by
    -- Keep the proof in the stable quadrature spelling, then normalize the
    -- resulting raw product derivative once.
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hpow.mul hquad).const_mul (b * c / (n.succ : ℝ))
  have h_value :
      (b * c / (n.succ : ℝ)) *
          (((p + q - 1) * h ^ (p + q - 2) *
                KernelMoment.quadratureSum p 2 (p - q) n.succ h) +
            h ^ (p + q - 1) *
              ((((p - q + 1) * KernelMoment.quadratureSum p 2 (p - q) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((p - q) + p) n.succ h) / h)) =
        ((2 * p * b * c / (n.succ : ℝ)) * h ^ (p + q - 2) *
          KernelMoment.quadratureSum p 3 (p - q) n.succ h) := by
    have h_inner :
        ((p + q - 1) * h ^ (p + q - 2) *
              KernelMoment.quadratureSum p 2 (p - q) n.succ h) +
            h ^ (p + q - 1) *
              ((((p - q + 1) * KernelMoment.quadratureSum p 2 (p - q) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((p - q) + p) n.succ h) / h) =
          (2 * p) * h ^ (p + q - 2) * KernelMoment.quadratureSum p 3 (p - q) n.succ h := by
      have h_raw :=
        quadraturePowMul_rawDeriv_eq
          (p := p) (r := p + q - 1) (s := p - q) (m := n.succ) h_h (by ring)
      have h_exp : p + q - 1 - 1 = p + q - 2 := by
        ring
      simpa [h_exp] using h_raw
    calc
      (b * c / (n.succ : ℝ)) *
          (((p + q - 1) * h ^ (p + q - 2) *
                KernelMoment.quadratureSum p 2 (p - q) n.succ h) +
            h ^ (p + q - 1) *
              ((((p - q + 1) * KernelMoment.quadratureSum p 2 (p - q) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((p - q) + p) n.succ h) / h))
          =
        (b * c / (n.succ : ℝ)) *
          ((2 * p) * h ^ (p + q - 2) * KernelMoment.quadratureSum p 3 (p - q) n.succ h) := by
            rw [h_inner]
      _ =
        ((2 * p * b * c / (n.succ : ℝ)) * h ^ (p + q - 2) *
          KernelMoment.quadratureSum p 3 (p - q) n.succ h) := by
            ring
  exact h_value ▸ h_prod

/-- Differentiating the variance mesh profile at a
positive mesh scale produces the clean `Q(3, 2p)` formula. -/
lemma meshProfileVariance_hasDerivAt_pos
    (p σ : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    HasDerivAt
      (fun u : ℝ ↦ meshProfileVariance p σ n u)
      ((2 * p * σ ^ 2 / ((n.succ : ℝ) * h ^ 2)) *
        KernelMoment.quadratureSum p 3 (2 * p) n.succ h)
      h := by
  have h_eventually :=
    meshProfileVariance_eventuallyEq_quadratureForm
      (p := p) (σ := σ) (n := n) h_h
  refine (Filter.EventuallyEq.hasDerivAt_iff h_eventually).2 ?_
  have hquad :=
    KernelMoment.quadratureSum_hasDerivAt_pos
      (p := p) (j := 2) (s := 2 * p) (m := n.succ) h_h
  have h_quot :
      HasDerivAt
        (fun u : ℝ ↦
          (σ ^ 2 / (n.succ : ℝ)) *
            (KernelMoment.quadratureSum p 2 (2 * p) n.succ u / u))
        ((σ ^ 2 / (n.succ : ℝ)) *
          ((((((2 * p + 1) * KernelMoment.quadratureSum p 2 (2 * p) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((2 * p) + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 2 (2 * p) n.succ h) / h ^ 2))
        h := by
    -- Differentiate the stable quotient form `Q(2, 2p, u) / u` first, then
    -- collapse the numerator by the named quadrature identities.
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hquad.div (hasDerivAt_id h) h_h.ne').const_mul (σ ^ 2 / (n.succ : ℝ)))
  have h_value :
      (σ ^ 2 / (n.succ : ℝ)) *
          ((((((2 * p + 1) * KernelMoment.quadratureSum p 2 (2 * p) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((2 * p) + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 2 (2 * p) n.succ h) / h ^ 2) =
        ((2 * p * σ ^ 2 / ((n.succ : ℝ) * h ^ 2)) *
          KernelMoment.quadratureSum p 3 (2 * p) n.succ h) := by
    have h_inner :
        ((((((2 * p + 1) * KernelMoment.quadratureSum p 2 (2 * p) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((2 * p) + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 2 (2 * p) n.succ h) / h ^ 2) =
          (2 * p * KernelMoment.quadratureSum p 3 (2 * p) n.succ h) / h ^ 2 := by
      calc
        ((((((2 * p + 1) * KernelMoment.quadratureSum p 2 (2 * p) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((2 * p) + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 2 (2 * p) n.succ h) / h ^ 2)
            =
          ((2 * p) * KernelMoment.quadratureSum p 2 (2 * p) n.succ h -
              (2 * p) * KernelMoment.quadratureSum p 3 ((2 * p) + p) n.succ h) / h ^ 2 := by
                simpa using
                  quadratureQuotientRawDeriv_eq
                    (p := p) (j := 2) (s := 2 * p) (m := n.succ) h_h
        _ =
          ((2 * p) *
              (KernelMoment.quadratureSum p 2 (2 * p) n.succ h -
                KernelMoment.quadratureSum p 3 ((2 * p) + p) n.succ h)) / h ^ 2 := by
                  ring
        _ = (2 * p * KernelMoment.quadratureSum p 3 (2 * p) n.succ h) / h ^ 2 := by
              rw [quadratureSum_two_sub_three_eq_three
                (p := p) (s := 2 * p) (m := n.succ) h_h]
    calc
      (σ ^ 2 / (n.succ : ℝ)) *
          ((((((2 * p + 1) * KernelMoment.quadratureSum p 2 (2 * p) n.succ h) -
                    (2 * p) * KernelMoment.quadratureSum p 3 ((2 * p) + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 2 (2 * p) n.succ h) / h ^ 2)
          =
        (σ ^ 2 / (n.succ : ℝ)) *
          ((2 * p * KernelMoment.quadratureSum p 3 (2 * p) n.succ h) / h ^ 2) := by
            rw [h_inner]
      _ =
        ((2 * p * σ ^ 2 / ((n.succ : ℝ) * h ^ 2)) *
          KernelMoment.quadratureSum p 3 (2 * p) n.succ h) := by
            ring
  exact h_value ▸ h_quot

/-- Differentiating the denominator defect at a
positive mesh scale yields the positive `Q(2, p)` contribution. -/
lemma meshProfileDefect_hasDerivAt_pos
    (p : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    HasDerivAt
      (fun u : ℝ ↦ meshProfileDefect p n u)
      ((p / ((n.succ : ℝ) * h ^ 2)) *
        KernelMoment.quadratureSum p 2 p n.succ h)
      h := by
  have h_eventually :=
    meshProfileDefect_eventuallyEq_quotientForm
      (p := p) (n := n) h_h
  refine (Filter.EventuallyEq.hasDerivAt_iff h_eventually).2 ?_
  have hquad :=
    KernelMoment.quadratureSum_hasDerivAt_pos
      (p := p) (j := 1) (s := 0) (m := n.succ) h_h
  have h_defect :
      HasDerivAt
        (fun u : ℝ ↦
          1 - (1 / (n.succ : ℝ)) *
            (KernelMoment.quadratureSum p 1 0 n.succ u / u))
        (-((1 / (n.succ : ℝ)) *
            ((((((0 + 1) * KernelMoment.quadratureSum p 1 0 n.succ h) -
                      ((1 : ℝ) * p) * KernelMoment.quadratureSum p 2 (0 + p) n.succ h) / h) *
                  h -
                KernelMoment.quadratureSum p 1 0 n.succ h) / h ^ 2)))
        h := by
    -- Differentiate the defect quotient under `const_sub`, so the final sign
    -- flip is handled once and the remaining numerator simplification is local.
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (((hquad.div (hasDerivAt_id h) h_h.ne').const_mul (1 / (n.succ : ℝ))).const_sub 1)
  have h_value :
      -((1 / (n.succ : ℝ)) *
          ((((((0 + 1) * KernelMoment.quadratureSum p 1 0 n.succ h) -
                    ((1 : ℝ) * p) * KernelMoment.quadratureSum p 2 (0 + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 1 0 n.succ h) / h ^ 2)) =
        ((p / ((n.succ : ℝ) * h ^ 2)) *
          KernelMoment.quadratureSum p 2 p n.succ h) := by
    have h_inner :
        ((((((0 + 1) * KernelMoment.quadratureSum p 1 0 n.succ h) -
                    ((1 : ℝ) * p) * KernelMoment.quadratureSum p 2 (0 + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 1 0 n.succ h) / h ^ 2) =
          (-(p * KernelMoment.quadratureSum p 2 p n.succ h)) / h ^ 2 := by
      calc
        ((((((0 + 1) * KernelMoment.quadratureSum p 1 0 n.succ h) -
                    ((1 : ℝ) * p) * KernelMoment.quadratureSum p 2 (0 + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 1 0 n.succ h) / h ^ 2)
            = (0 * KernelMoment.quadratureSum p 1 0 n.succ h -
                ((1 : ℝ) * p) * KernelMoment.quadratureSum p 2 (0 + p) n.succ h) / h ^ 2 := by
                  simpa using
                    quadratureQuotientRawDeriv_eq
                      (p := p) (j := 1) (s := 0) (m := n.succ) h_h
        _ = (-(p * KernelMoment.quadratureSum p 2 p n.succ h)) / h ^ 2 := by
              ring
    calc
      -((1 / (n.succ : ℝ)) *
          ((((((0 + 1) * KernelMoment.quadratureSum p 1 0 n.succ h) -
                    ((1 : ℝ) * p) * KernelMoment.quadratureSum p 2 (0 + p) n.succ h) / h) *
                h -
              KernelMoment.quadratureSum p 1 0 n.succ h) / h ^ 2))
          =
        -((1 / (n.succ : ℝ)) * ((-(p * KernelMoment.quadratureSum p 2 p n.succ h)) / h ^ 2)) := by
            rw [h_inner]
      _ =
        ((p / ((n.succ : ℝ) * h ^ 2)) *
          KernelMoment.quadratureSum p 2 p n.succ h) := by
            ring
  exact h_value ▸ h_defect

/-- The quotient-rule numerator controlling the
derivative of `meshProfileQuotient` at a positive mesh scale `h`. -/
abbrev meshProfileQuotientBalance
    (b c p q σ : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  ((((2 * p * b * c / (n.succ : ℝ)) * h ^ (p + q - 2) *
        KernelMoment.quadratureSum p 3 (p - q) n.succ h) +
      ((2 * p * σ ^ 2 / ((n.succ : ℝ) * h ^ 2)) *
        KernelMoment.quadratureSum p 3 (2 * p) n.succ h)) *
      meshProfileDefect p n h) -
    (2 : ℝ) * (meshProfileBias b c p q n h + meshProfileVariance p σ n h) *
      ((p / ((n.succ : ℝ) * h ^ 2)) *
        KernelMoment.quadratureSum p 2 p n.succ h)

/-- Differentiating `meshProfileQuotient` at a
positive mesh scale reduces to the named quotient-rule balance. -/
lemma meshProfileQuotient_hasDerivAt_pos
    (b c p q σ : ℝ) (n : ℕ) {h : ℝ} (h_h : 0 < h) :
    HasDerivAt
      (fun u : ℝ ↦ meshProfileQuotient b c p q σ n u)
      (meshProfileQuotientBalance b c p q σ n h / (meshProfileDefect p n h) ^ 3)
      h := by
  let numeratorDeriv :=
    ((2 * p * b * c / (n.succ : ℝ)) * h ^ (p + q - 2) *
        KernelMoment.quadratureSum p 3 (p - q) n.succ h) +
      ((2 * p * σ ^ 2 / ((n.succ : ℝ) * h ^ 2)) *
        KernelMoment.quadratureSum p 3 (2 * p) n.succ h)
  let defectDeriv :=
    (p / ((n.succ : ℝ) * h ^ 2)) *
      KernelMoment.quadratureSum p 2 p n.succ h
  have h_num :=
    (meshProfileBias_hasDerivAt_pos (b := b) (c := c) (p := p) (q := q) (n := n) h_h).add
      (meshProfileVariance_hasDerivAt_pos (p := p) (σ := σ) (n := n) h_h)
  have h_defect :
      HasDerivAt (fun u : ℝ ↦ meshProfileDefect p n u) defectDeriv h :=
    meshProfileDefect_hasDerivAt_pos (p := p) (n := n) h_h
  have h_den := h_defect.mul h_defect
  have h_defect_ne : meshProfileDefect p n h ≠ 0 := by
    exact ne_of_gt (meshProfileDefect_pos (p := p) (n := n) h_h)
  have h_quot :=
    h_num.div h_den (mul_ne_zero h_defect_ne h_defect_ne)
  have h_quot_mesh_eq :
      (fun u : ℝ ↦
          (meshProfileBias b c p q n u + meshProfileVariance p σ n u) /
            (meshProfileDefect p n u * meshProfileDefect p n u)) =ᶠ[nhds h]
        (((fun u : ℝ ↦ meshProfileBias b c p q n u) + fun u ↦ meshProfileVariance p σ n u) /
          ((fun u : ℝ ↦ meshProfileDefect p n u) * fun u ↦ meshProfileDefect p n u)) := by
    refine Filter.Eventually.of_forall ?_
    intro u
    simp [Pi.add_apply, Pi.mul_apply, Pi.div_apply]
  have h_quot_mesh :
      HasDerivAt
        (fun u : ℝ ↦ meshProfileQuotient b c p q σ n u)
        ((numeratorDeriv * (meshProfileDefect p n h * meshProfileDefect p n h) -
            (meshProfileBias b c p q n h + meshProfileVariance p σ n h) *
              (defectDeriv * meshProfileDefect p n h +
                meshProfileDefect p n h * defectDeriv)) /
          (meshProfileDefect p n h * meshProfileDefect p n h) ^ 2)
        h := by
    have h_quot_mesh_raw :
        HasDerivAt
          (fun u : ℝ ↦
            (meshProfileBias b c p q n u + meshProfileVariance p σ n u) /
              (meshProfileDefect p n u * meshProfileDefect p n u))
          ((numeratorDeriv * (meshProfileDefect p n h * meshProfileDefect p n h) -
              (meshProfileBias b c p q n h + meshProfileVariance p σ n h) *
                (defectDeriv * meshProfileDefect p n h +
                  meshProfileDefect p n h * defectDeriv)) /
            (meshProfileDefect p n h * meshProfileDefect p n h) ^ 2)
          h :=
      (Filter.EventuallyEq.hasDerivAt_iff h_quot_mesh_eq).2 h_quot
    have h_profile_eq :
        (fun u : ℝ ↦ meshProfileQuotient b c p q σ n u) =ᶠ[nhds h]
          (fun u : ℝ ↦
            (meshProfileBias b c p q n u + meshProfileVariance p σ n u) /
              (meshProfileDefect p n u * meshProfileDefect p n u)) := by
      refine Filter.Eventually.of_forall ?_
      intro u
      simp [meshProfileQuotient, pow_two]
    -- Assemble the quotient derivative before rewriting the raw denominator
    -- product into the named square and balance forms.
    exact (Filter.EventuallyEq.hasDerivAt_iff h_profile_eq).2 h_quot_mesh_raw
  have h_value :
      ((numeratorDeriv * (meshProfileDefect p n h * meshProfileDefect p n h) -
          (meshProfileBias b c p q n h + meshProfileVariance p σ n h) *
            (defectDeriv * meshProfileDefect p n h +
              meshProfileDefect p n h * defectDeriv)) /
        (meshProfileDefect p n h * meshProfileDefect p n h) ^ 2) =
      meshProfileQuotientBalance b c p q σ n h / (meshProfileDefect p n h) ^ 3 := by
    -- Cancel one positive defect factor so the derivative lands in the named
    -- balance spelling used by the downstream chain-rule argument.
    dsimp [meshProfileQuotientBalance, numeratorDeriv, defectDeriv]
    field_simp [h_defect_ne]
    ring
  -- Rewrite the assembled quotient-rule derivative to the owner-level balance
  -- expression expected by the rest of the file.
  exact h_value ▸ h_quot_mesh

/-- For a positive large-mesh variable `x`, the first
reciprocal kernel differs from its leading `x⁻¹` term by at most the square
tail `x⁻²`. -/
lemma largeMeshReciprocal_error_abs_le_invSq
    {x : ℝ} (h_x : 0 < x) :
    |1 / (1 + x) - 1 / x| ≤ 1 / x ^ (2 : ℕ) := by
  have h_one_add_pos : 0 < 1 + x := by
    linarith
  have h_diff_nonpos : 1 / (1 + x) - 1 / x ≤ 0 := by
    -- The larger denominator `1 + x` makes the first reciprocal smaller.
    exact sub_nonpos.mpr (one_div_le_one_div_of_le h_x (by linarith : x ≤ 1 + x))
  have h_prod_le : x ^ (2 : ℕ) ≤ x * (1 + x) := by
    nlinarith
  have h_prod_pos : 0 < x ^ (2 : ℕ) := by
    positivity
  have h_recip_bound : 1 / (x * (1 + x)) ≤ 1 / x ^ (2 : ℕ) := by
    -- Bounding the exact error reduces to comparing the two positive denominators.
    simpa [pow_two] using one_div_le_one_div_of_le h_prod_pos h_prod_le
  calc
    |1 / (1 + x) - 1 / x|
        = -(1 / (1 + x) - 1 / x) := by
            exact abs_of_nonpos h_diff_nonpos
    _ = 1 / x - 1 / (1 + x) := by
          ring
    _ = 1 / (x * (1 + x)) := by
          field_simp [h_x.ne', h_one_add_pos.ne']
          ring
    _ ≤ 1 / x ^ (2 : ℕ) := h_recip_bound

/-- The fixed-mesh variance profile satisfies the
algebraic decomposition `x² / (1 + x)² = 1 - 2 / (1 + x) + 1 / (1 + x)²`
used in the balanced branch. -/
lemma modeProfileSquare_eq_one_sub_twoDiv_add_invSq
    {x : ℝ} (h_x : 0 < x) :
    x ^ (2 : ℕ) / (1 + x) ^ (2 : ℕ) =
      1 - 2 / (1 + x) + 1 / (1 + x) ^ (2 : ℕ) := by
  have h_den_ne : (1 + x) ^ (2 : ℕ) ≠ 0 := by
    positivity
  -- Clear the positive square denominator and normalize the numerator once.
  field_simp [h_den_ne, h_x.ne', h_x.ne'.symm]
  ring

end TikhonovGcv
