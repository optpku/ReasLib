/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.GcvComparison
import ReasLib.MeasureTheory.Function.L2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buffered comparisons for lower bounds on TSVD GCV cutoffs

A buffered cutoff gives a strict competitor below each fixed fraction of
the benchmark when the cleared residual upper envelope holds.
-/

public section

open scoped Asymptotics TsvdEstimation.Notation
open TsvdEstimation

namespace TsvdGcv

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A pointwise sub-benchmark truncation level with
`1 ≤ δ * β` still leaves at least one full benchmark step between `m` and
`β`. -/
private lemma scaledSubbenchmark_gapCount_pos
    (δ : ℝ)
    (m β : ℕ)
    (hδ_large : 1 ≤ δ * (β : ℝ))
    (hm_scaled : (m : ℝ) ≤ (1 - δ) * (β : ℝ)) :
    m < β := by
  -- The scaled lower-bound hypothesis makes the benchmark gap `β - m`
  -- strictly positive once `δ * β` is at least `1`.
  by_contra h_not_lt
  have hβ_le_m : β ≤ m := Nat.le_of_not_gt h_not_lt
  have hβ_le_scaled : (β : ℝ) ≤ (1 - δ) * (β : ℝ) := by
    exact le_trans (by exact_mod_cast hβ_le_m) hm_scaled
  have hδβ_le_zero : δ * (β : ℝ) ≤ 0 := by
    linarith
  linarith

/-- Under the half-data-size regime, the benchmark gap
dominates every sub-benchmark deficit `β - m`. -/
private lemma scaledSubbenchmark_gapControl
    (n m β : ℕ)
    (hmβ : m ≤ β)
    (hβ_half : 2 * β < n) :
    ((β - m : ℕ) : ℝ) < ((n - β : ℕ) : ℝ) := by
  -- Compare the benchmark deficit `β - m` against the denominator gap `n - β`
  -- after reducing everything to the strict half-data-size inequality.
  have hnat : β - m < n - β := by
    omega
  exact_mod_cast hnat

/-- The buffered left-scaled comparison index attached
to a benchmark `β` is the floor of the interior scale `(1 - δ / 2) * β`. -/
@[expose] noncomputable def leftScaledComparisonIndex
    (δ : ℝ)
    (β : ℕ) : ℕ :=
  Nat.floor ((1 - δ / 2) * (β : ℝ))

/-- For `0 < δ < 1`, the buffered left-scaled
comparison index stays strictly below the benchmark `β`. -/
lemma leftScaledComparisonIndex_lt
    {δ : ℝ}
    {β : ℕ}
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (hβ_pos : 0 < (β : ℝ)) :
    leftScaledComparisonIndex δ β < β := by
  let x : ℝ := (1 - δ / 2) * (β : ℝ)
  have hscale_nonneg : 0 ≤ 1 - δ / 2 := by
    linarith
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hfloor_le : (leftScaledComparisonIndex δ β : ℝ) ≤ x := by
    simpa [leftScaledComparisonIndex, x] using Nat.floor_le hx_nonneg
  have hx_lt_beta : x < (β : ℝ) := by
    dsimp [x]
    nlinarith
  -- Compare the floor directly to the benchmark in the real-valued spelling,
  -- then cast the strict inequality back to naturals.
  exact_mod_cast (lt_of_le_of_lt hfloor_le hx_lt_beta)

/-- If `m` lies below `(1 - δ) * β` and the benchmark
gap satisfies `(δ / 2) * β ≥ 1`, then the buffered left-scaled comparison
index lies strictly to the right of `m`. -/
lemma lt_leftScaledComparisonIndex_of_scaledUpperBound
    {δ : ℝ}
    {m β : ℕ}
    (hm_scaled : (m : ℝ) ≤ (1 - δ) * (β : ℝ))
    (h_gap_large : 1 ≤ (δ / 2) * (β : ℝ)) :
    m < leftScaledComparisonIndex δ β := by
  let x : ℝ := (1 - δ / 2) * (β : ℝ)
  have hbuffer :
      (1 - δ) * (β : ℝ) ≤ x - 1 := by
    dsimp [x]
    linarith
  have hx_floor :
      x - 1 < (leftScaledComparisonIndex δ β : ℝ) := by
    have hlt :
        x < (leftScaledComparisonIndex δ β : ℝ) + 1 := by
      simpa [leftScaledComparisonIndex, x] using Nat.lt_floor_add_one x
    linarith
  -- The buffered floor loses at most one unit, and `h_gap_large` gives exactly
  -- the one-unit margin needed to stay strictly above `m`.
  have hm_lt_floor : (m : ℝ) < leftScaledComparisonIndex δ β := by
    exact lt_of_le_of_lt (le_trans hm_scaled hbuffer) hx_floor
  exact_mod_cast hm_lt_floor

/-- Once the benchmark index is large enough, the
buffered left-scaled comparison index is eventually GCV-admissible and lies
strictly between every admissible `m ≤ (1 - δ) * β_n` and the benchmark
`β_n = optimalIndex b c p q σ n`. -/
lemma leftScaledComparisonIndex_eventually_mem_and_between
    (b c p q σ δ : ℝ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ∀ᶠ n in Filter.atTop,
      ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
        (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
        let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
        k ∈ TsvdGcv.gcvAdmissibleIndexSet n ∧
          m < k ∧
          k < optimalIndex b c p q σ n ∧
          0 < (optimalIndex b c p q σ n : ℝ) - k := by
  have hβ_large :
      ∀ᶠ n in Filter.atTop, (2 / δ : ℝ) ≤ (optimalIndex b c p q σ n : ℝ) :=
    (optimalIndexCast_tendstoAtTop b c p q σ h_b h_c h_p h_q h_σ).eventually
      (Filter.Ici_mem_atTop (2 / δ : ℝ))
  filter_upwards [h_optimalIndex_mem, hβ_large] with n hβ_mem hβ_large
  intro m hm_mem hm_scaled
  let β : ℕ := optimalIndex b c p q σ n
  let k : ℕ := leftScaledComparisonIndex δ β
  have hm_lt : m < n := (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n m).1 hm_mem |>.2
  have hβ_lt : β < n := (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n β).1 hβ_mem |>.2
  have hβ_pos : 0 < (β : ℝ) := by
    have hthreshold_pos : 0 < (2 / δ : ℝ) := by
      positivity
    exact lt_of_lt_of_le hthreshold_pos hβ_large
  have h_gap_large : 1 ≤ (δ / 2) * (β : ℝ) := by
    have hmul :
        (δ / 2) * (2 / δ : ℝ) ≤ (δ / 2) * (β : ℝ) := by
      exact mul_le_mul_of_nonneg_left hβ_large (by positivity : 0 ≤ δ / 2)
    have hunit : (δ / 2) * (2 / δ : ℝ) = 1 := by
      field_simp [hδ_pos.ne']
    linarith
  have hk_lt_beta : k < β :=
    leftScaledComparisonIndex_lt hδ_pos hδ_lt_one hβ_pos
  have hm_lt_k : m < k :=
    lt_leftScaledComparisonIndex_of_scaledUpperBound
      (δ := δ) (m := m) (β := β) hm_scaled h_gap_large
  have hk_mem : k ∈ TsvdGcv.gcvAdmissibleIndexSet n := by
    -- The buffered comparison index inherits admissibility from the benchmark
    -- because it stays strictly below `β < n`.
    rw [TsvdGcv.mem_gcvAdmissibleIndexSet_iff]
    refine ⟨⟨Nat.zero_le _, Nat.le_of_lt (lt_trans hk_lt_beta hβ_lt)⟩, ?_⟩
    exact lt_trans hk_lt_beta hβ_lt
  have hk_lt_beta_real : (k : ℝ) < (β : ℝ) := by
    exact_mod_cast hk_lt_beta
  -- Collect the admissibility and order information into the exact interface
  -- needed by the later strict-comparison proof.
  refine ⟨hk_mem, hm_lt_k, hk_lt_beta, ?_⟩
  exact sub_pos.mpr hk_lt_beta_real

/-- Every singular-mode signal term up to the buffered
left-scaled comparison index carries a fixed multiplicative gain over the
benchmark noise scale. -/
private lemma leftScaledComparison_stepGainLowerBound
    (b c p q σ δ : ℝ)
    (n j : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (hn : 0 < n)
    (hj_pos : 0 < j)
    (hj_le :
      j ≤ leftScaledComparisonIndex δ (optimalIndex b c p q σ n)) :
    (1 - δ / 2) ^ (-(p + q)) * σ ^ 2 ≤
      (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) := by
  let β : ℕ := optimalIndex b c p q σ n
  let profile : ℝ := optimalIndexProfile b c p q σ n
  have hscale_pos : 0 < 1 - δ / 2 := by
    linarith
  have hscale_nonneg : 0 ≤ 1 - δ / 2 := hscale_pos.le
  have hprofile_pos : 0 < profile := by
    -- The benchmark profile is positive at positive data size.
    dsimp [profile]
    rw [optimalIndexProfile_def]
    positivity
  have hprofile_nonneg : 0 ≤ profile := hprofile_pos.le
  have hβ_le_profile : (β : ℝ) ≤ profile := by
    -- The floor-defined benchmark lies below its explicit profile.
    dsimp [β, profile]
    rw [optimalIndex_def]
    simpa only [profile, optimalIndexProfile_def] using (Nat.floor_le hprofile_nonneg)
  have hk_le_scaledβ :
      (leftScaledComparisonIndex δ β : ℝ) ≤ (1 - δ / 2) * (β : ℝ) := by
    -- The buffered comparison index is the floor of the scaled benchmark.
    have hx_nonneg : 0 ≤ (1 - δ / 2) * (β : ℝ) := by
      positivity
    simpa [leftScaledComparisonIndex] using
      (Nat.floor_le hx_nonneg : (Nat.floor ((1 - δ / 2) * (β : ℝ)) : ℝ) ≤ _)
  have hj_real_pos : 0 < (j : ℝ) := by
    exact_mod_cast hj_pos
  have hj_le_scaledProfile : (j : ℝ) ≤ (1 - δ / 2) * profile := by
    -- Move the nat inequality `j ≤ kδ` through the floor bound and then from
    -- the floor-defined benchmark to the explicit profile.
    calc
      (j : ℝ) ≤ leftScaledComparisonIndex δ β := by exact_mod_cast hj_le
      _ ≤ (1 - δ / 2) * (β : ℝ) := hk_le_scaledβ
      _ ≤ (1 - δ / 2) * profile := by
            exact mul_le_mul_of_nonneg_left hβ_le_profile hscale_nonneg
  have hscaled_negpow_le :
      ((1 - δ / 2) * profile) ^ (-(p + q)) ≤ (j : ℝ) ^ (-(p + q)) := by
    -- Negative powers are decreasing, so the buffered window retains a fixed
    -- fraction of the benchmark signal scale.
    exact Real.rpow_le_rpow_of_nonpos hj_real_pos hj_le_scaledProfile (by linarith)
  have hroot :
      b * c * profile ^ (-(p + q)) = (σ ^ 2) / (n : ℝ) :=
    optimalIndexProfile_root_eq b c p q σ n h_b h_c h_p h_q h_σ hn
  have hscaledProfile_signal :
      (1 - δ / 2) ^ (-(p + q)) * σ ^ 2 =
        (n : ℝ) * (b * c * (((1 - δ / 2) * profile) ^ (-(p + q)))) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    calc
      (1 - δ / 2) ^ (-(p + q)) * σ ^ 2
          = (1 - δ / 2) ^ (-(p + q)) *
              ((n : ℝ) * (b * c * profile ^ (-(p + q)))) := by
                rw [hroot]
                field_simp [hn_ne]
      _ = (n : ℝ) *
            (b * c * ((1 - δ / 2) ^ (-(p + q)) * profile ^ (-(p + q)))) := by
              ring
      _ = (n : ℝ) * (b * c * (((1 - δ / 2) * profile) ^ (-(p + q)))) := by
            congr 3
            symm
            rw [Real.mul_rpow hscale_nonneg hprofile_nonneg]
  have hcoeff_nonneg : 0 ≤ (n : ℝ) * (b * c) := by
    positivity
  have htarget :
      (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q))) =
        (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp [hn_ne]
  -- Normalize the buffered gain at the explicit profile, then use monotonicity
  -- on the whole left-scaled window before restoring the cleared `n^2` form.
  calc
    (1 - δ / 2) ^ (-(p + q)) * σ ^ 2
        = (n : ℝ) * (b * c * (((1 - δ / 2) * profile) ^ (-(p + q)))) :=
          hscaledProfile_signal
    _ ≤ (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q))) := by
          have hbc_nonneg : 0 ≤ b * c := by positivity
          have hinner :
              b * c * (((1 - δ / 2) * profile) ^ (-(p + q))) ≤
                b * c * (j : ℝ) ^ (-(p + q)) :=
            mul_le_mul_of_nonneg_left hscaled_negpow_le hbc_nonneg
          exact mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ (n : ℝ))
    _ = (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) := htarget

/-- Telescoping from an admissible index `m` up to the
buffered left-scaled comparison index yields a cleared residual gap with the
sharpened coefficient `1 + (1 - δ / 2) ^ (-(p + q))`. -/
lemma leftScaledComparison_residualGapLowerBound
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ δ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (n m : ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (hm_lt_k :
      m < leftScaledComparisonIndex δ (optimalIndex b c p q σ n))
    (h_optimalIndex_mem :
      optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
    (1 + (1 - δ / 2) ^ (-(p + q))) * ((k - m : ℕ) : ℝ) * σ ^ 2 +
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k ≤
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m := by
  let β : ℕ := optimalIndex b c p q σ n
  let k : ℕ := leftScaledComparisonIndex δ β
  let gainδ : ℝ := 1 + (1 - δ / 2) ^ (-(p + q))
  let stepTerm : ℕ → ℝ := fun j ↦
    b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ) + (σ ^ 2) / (n : ℝ) ^ 2
  have hβ_lt : β < n :=
    (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n β).1 h_optimalIndex_mem |>.2
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le β) hβ_lt
  have hmk : m ≤ k := Nat.le_of_lt hm_lt_k
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le m) hm_lt_k
  have hβ_pos_nat : 0 < β := by
    by_contra hβ_nonpos
    have hβ_zero : β = 0 := Nat.eq_zero_of_not_pos hβ_nonpos
    have hk_zero : k = 0 := by
      simp [k, β, hβ_zero, leftScaledComparisonIndex]
    exact hk_pos.ne' hk_zero
  have hβ_pos : 0 < (β : ℝ) := by
    exact_mod_cast hβ_pos_nat
  have hkβ : k ≤ β := Nat.le_of_lt (leftScaledComparisonIndex_lt hδ_pos hδ_lt_one hβ_pos)
  have hk_le_n : k ≤ n := le_trans hkβ (Nat.le_of_lt hβ_lt)
  have htel :
      expectedResidualObjective μ K Rtsvd fTrue η n k +
          Finset.sum (Finset.Icc (m + 1) k) stepTerm ≤
        expectedResidualObjective μ K Rtsvd fTrue η n m :=
    expectedResidualObjective_telescope_lowerBound
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (η := η)
      (Rtsvd := Rtsvd) (n := n) (m := m) (k := k)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) hmk hk_le_n
  have hsum_lower :
      gainδ * ((k - m : ℕ) : ℝ) * σ ^ 2 ≤
        (n : ℝ) ^ 2 * Finset.sum (Finset.Icc (m + 1) k) stepTerm := by
    have hterm_lower :
        ∀ j ∈ Finset.Icc (m + 1) k, gainδ * σ ^ 2 ≤ (n : ℝ) ^ 2 * stepTerm j := by
      intro j hj
      have hj_bounds : m + 1 ≤ j ∧ j ≤ k := by
        simpa [Finset.mem_Icc] using hj
      have hj_pos : 0 < j := lt_of_lt_of_le (Nat.succ_pos _) hj_bounds.1
      have hsignal_cleared :
          (1 - δ / 2) ^ (-(p + q)) * σ ^ 2 ≤
            (n : ℝ) ^ 2 * (b * c * (j : ℝ) ^ (-(p + q)) / (n : ℝ)) :=
        leftScaledComparison_stepGainLowerBound
          (b := b) (c := c) (p := p) (q := q) (σ := σ) (δ := δ)
          (n := n) (j := j) (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q)
          (h_σ := h_σ) (hδ_pos := hδ_pos) (hδ_lt_one := hδ_lt_one)
          (hn := hn) (hj_pos := hj_pos) (hj_le := by
            simpa [k, β] using hj_bounds.2)
      have hnoise_cleared :
          σ ^ 2 = (n : ℝ) ^ 2 * ((σ ^ 2) / (n : ℝ) ^ 2) := by
        field_simp [pow_two, (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn)]
      -- Each buffered comparison step contributes the sharpened signal gain
      -- plus the usual noise-window term after clearing `n^-2`.
      dsimp [gainδ, stepTerm]
      nlinarith [hsignal_cleared, hnoise_cleared]
    have hsum_lower' :
        Finset.sum (Finset.Icc (m + 1) k) (fun _ ↦ gainδ * σ ^ 2) ≤
          Finset.sum (Finset.Icc (m + 1) k) (fun j ↦ (n : ℝ) ^ 2 * stepTerm j) :=
      Finset.sum_le_sum fun j hj ↦ hterm_lower j hj
    have hconst :
        Finset.sum (Finset.Icc (m + 1) k) (fun _ ↦ gainδ * σ ^ 2) =
          gainδ * ((k - m : ℕ) : ℝ) * σ ^ 2 := by
      have hcard : 1 + k - (m + 1) = k - m := by
        omega
      have hsum_const :
          Finset.sum (Finset.Icc (m + 1) k) (fun _ ↦ gainδ * σ ^ 2) =
            (((Finset.Icc (m + 1) k).card : ℕ) : ℝ) * (gainδ * σ ^ 2) := by
        simpa [nsmul_eq_mul] using
          (Finset.sum_eq_card_nsmul
            (s := Finset.Icc (m + 1) k)
            (f := fun _ : ℕ ↦ gainδ * σ ^ 2)
            (b := gainδ * σ ^ 2)
            (fun _ _ ↦ rfl))
      have hcard_nat : (Finset.Icc (m + 1) k).card = k + 1 - (m + 1) := by
        simp
      rw [hsum_const, hcard_nat]
      simp [hcard, gainδ, mul_assoc, mul_comm, mul_left_comm]
    have hscaled :
        Finset.sum (Finset.Icc (m + 1) k) (fun j ↦ (n : ℝ) ^ 2 * stepTerm j) =
          (n : ℝ) ^ 2 * Finset.sum (Finset.Icc (m + 1) k) stepTerm := by
      symm
      rw [Finset.mul_sum]
    simpa [hconst, hscaled] using hsum_lower'
  have htel_cleared :
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k +
          ((n : ℝ) ^ 2) * Finset.sum (Finset.Icc (m + 1) k) stepTerm ≤
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m := by
    have hmul := mul_le_mul_of_nonneg_left htel (show 0 ≤ (n : ℝ) ^ 2 by positivity)
    simpa [mul_add, add_mul, stepTerm, mul_assoc, mul_left_comm, mul_comm] using hmul
  -- Combine the cleared telescope with the sharpened buffered-step gain.
  dsimp [k, gainδ]
  nlinarith [htel_cleared, hsum_lower]

/-- Benchmark sublinearity upgrades to domination by
the buffered denominator gap `n - kδ` for the left-scaled comparison index. -/
private lemma leftScaledComparisonIndex_betaGapDominated_eventually
    (b c p q σ δ θ : ℝ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (hθ_pos : 0 < θ)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ∀ᶠ n in Filter.atTop,
      let β := optimalIndex b c p q σ n
      let k := leftScaledComparisonIndex δ β
      (β : ℝ) ≤ θ * (((n - k : ℕ) : ℝ)) := by
  let r : ℝ := θ / (1 + θ)
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hratio_dist :
      ∀ᶠ n in Filter.atTop,
        dist (optimalIndexProfile b c p q σ n / (n : ℝ)) 0 < r :=
    (Metric.tendsto_nhds.1
      (optimalIndexProfile_div_dataSize_tendsto_zero b c p q σ h_b h_c h_p h_q h_σ))
      r hr_pos
  filter_upwards
    [hratio_dist, h_optimalIndex_mem, Filter.Ici_mem_atTop 1]
    with n hn_ratio hβ_mem hn_one
  let β : ℕ := optimalIndex b c p q σ n
  let k : ℕ := leftScaledComparisonIndex δ β
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast hn_one
  have hprofile_pos0 : 0 ≤ optimalIndexProfile b c p q σ n := by
    rw [optimalIndexProfile_def]
    positivity
  have hprofile_ratio_nonneg : 0 ≤ optimalIndexProfile b c p q σ n / (n : ℝ) := by
    positivity
  have hprofile_abs :
      |optimalIndexProfile b c p q σ n / (n : ℝ)| < r := by
    have hratio_abs :
        |optimalIndexProfile b c p q σ n| / (n : ℝ) < r := by
      simpa [Real.dist_eq, abs_of_pos hn_pos] using hn_ratio
    simpa [abs_div, abs_of_nonneg hprofile_pos0, abs_of_pos hn_pos] using hratio_abs
  have hprofile_small :
      optimalIndexProfile b c p q σ n / (n : ℝ) < r := by
    simpa [abs_of_nonneg hprofile_ratio_nonneg] using hprofile_abs
  have hβ_lt : β < n :=
    (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n β).1 hβ_mem |>.2
  have hβ_le_profile : (β : ℝ) ≤ optimalIndexProfile b c p q σ n := by
    dsimp [β]
    rw [optimalIndex_def]
    simpa only [optimalIndexProfile_def] using (Nat.floor_le hprofile_pos0)
  have hβ_frac :
      (β : ℝ) / (n : ℝ) < r := by
    exact lt_of_le_of_lt (by gcongr) hprofile_small
  have hβ_gap :
      (β : ℝ) ≤ θ * (((n - β : ℕ) : ℝ)) := by
    have hβ_le_n : β ≤ n := Nat.le_of_lt hβ_lt
    have hgap_eq : (((n - β : ℕ) : ℝ)) = (n : ℝ) - (β : ℝ) := by
      simpa using (Nat.cast_sub hβ_le_n : ((n - β : ℕ) : ℝ) = (n : ℝ) - (β : ℝ))
    have hβ_le_frac : (β : ℝ) ≤ r * (n : ℝ) := by
      have hβ_lt_mul : (β : ℝ) < r * (n : ℝ) := by
        have := (div_lt_iff₀ hn_pos).mp hβ_frac
        nlinarith
      exact le_of_lt hβ_lt_mul
    dsimp [r] at hβ_le_frac
    rw [hgap_eq]
    have hθ1_pos : 0 < 1 + θ := by
      linarith
    have hscaled :
        (β : ℝ) * (1 + θ) ≤ θ * (n : ℝ) := by
      have hscaled' := mul_le_mul_of_nonneg_right hβ_le_frac hθ1_pos.le
      have hcancel : (1 + θ) * (θ / (1 + θ)) = θ := by
        field_simp [hθ1_pos.ne']
      simpa [mul_assoc, mul_left_comm, mul_comm, hcancel] using hscaled'
    nlinarith [hscaled]
  have hk_le_beta : k ≤ β := by
    have hscaled_nonneg : 0 ≤ (1 - δ / 2) * (β : ℝ) := by
      have hscale_nonneg : 0 ≤ 1 - δ / 2 := by
        linarith
      exact mul_nonneg hscale_nonneg (by positivity)
    have hk_le_scaled : (k : ℝ) ≤ (1 - δ / 2) * (β : ℝ) := by
      simpa [k, leftScaledComparisonIndex] using
        (Nat.floor_le hscaled_nonneg :
          (Nat.floor ((1 - δ / 2) * (β : ℝ)) : ℝ) ≤ (1 - δ / 2) * (β : ℝ))
    have hscaled_le_beta : (1 - δ / 2) * (β : ℝ) ≤ (β : ℝ) := by
      nlinarith
    exact_mod_cast (le_trans hk_le_scaled hscaled_le_beta)
  have hgap_mono : (((n - β : ℕ) : ℝ)) ≤ (((n - k : ℕ) : ℝ)) := by
    exact_mod_cast (Nat.sub_le_sub_left hk_le_beta n)
  -- First compare `β` against the benchmark gap `n - β`, then enlarge that gap
  -- to the buffered denominator `n - kδ`.
  calc
    (β : ℝ) ≤ θ * (((n - β : ℕ) : ℝ)) := hβ_gap
    _ ≤ θ * (((n - k : ℕ) : ℝ)) := by gcongr

/-- Once the benchmark is positive, the finite window
between the buffered comparison index and the benchmark contributes only
`O((β - kδ) * σ²)` to the cleared residual numerator. -/
private lemma leftScaledComparison_initialTailUpperBound_eventually
    (b c p q σ δ : ℝ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ∀ᶠ n in Filter.atTop,
      let β := optimalIndex b c p q σ n
      let k := leftScaledComparisonIndex δ β
      (n : ℝ) *
          Finset.sum (Finset.Icc (k + 1) β) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q))) ≤
        ((((1 - δ / 2) / 2) : ℝ) ^ (-(p + q))) *
          (((β - k : ℕ) : ℝ) * σ ^ 2) := by
  have hβ_pos_eventually :
      ∀ᶠ n in Filter.atTop, 0 < (optimalIndex b c p q σ n : ℝ) :=
    optimalIndexCast_eventually_pos b c p q σ h_b h_c h_p h_q h_σ
  filter_upwards [h_optimalIndex_mem, hβ_pos_eventually] with n hβ_mem hβ_pos
  let β : ℕ := optimalIndex b c p q σ n
  let k : ℕ := leftScaledComparisonIndex δ β
  let C : ℝ := ((((1 - δ / 2) / 2) : ℝ) ^ (-(p + q)))
  have hβ_pos_nat : 0 < β := Nat.cast_pos.mp hβ_pos
  have hβ_lt : β < n :=
    (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n β).1 hβ_mem |>.2
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le β) hβ_lt
  have hprofile_pos : 0 < optimalIndexProfile b c p q σ n := by
    rw [optimalIndexProfile_def]
    positivity
  have hprofile_le_twoβ : optimalIndexProfile b c p q σ n ≤ 2 * (β : ℝ) := by
    have hprofile_lt :
        optimalIndexProfile b c p q σ n <
          ((β + 1 : ℕ) : ℝ) := by
      simpa [β] using optimalIndexProfile_lt_succ b c p q σ n
    have hβ_succ_le : ((β + 1 : ℕ) : ℝ) ≤ 2 * (β : ℝ) := by
      have hnat : β + 1 ≤ 2 * β := by
        omega
      exact_mod_cast hnat
    exact le_trans (le_of_lt hprofile_lt) hβ_succ_le
  have hC_signal :
      b * c * ((((1 - δ / 2) / 2) * optimalIndexProfile b c p q σ n) ^ (-(p + q))) =
        C * ((σ ^ 2) / (n : ℝ)) := by
    have hmul_rpow :
        ((((1 - δ / 2) / 2) * optimalIndexProfile b c p q σ n) ^ (-(p + q))) =
          ((((1 - δ / 2) / 2) : ℝ) ^ (-(p + q))) *
            (optimalIndexProfile b c p q σ n) ^ (-(p + q)) := by
      have hcompFactor_nonneg : 0 ≤ (((1 - δ / 2) / 2) : ℝ) := by
        linarith
      rw [Real.mul_rpow
        hcompFactor_nonneg
        hprofile_pos.le]
    -- Normalize the comparison scale against the explicit benchmark profile.
    calc
      b * c * ((((1 - δ / 2) / 2) * optimalIndexProfile b c p q σ n) ^ (-(p + q)))
          =
        C * (b * c * (optimalIndexProfile b c p q σ n) ^ (-(p + q))) := by
            rw [hmul_rpow]
            ring
      _ = C * ((σ ^ 2) / (n : ℝ)) := by
            rw [optimalIndexProfile_root_eq b c p q σ n h_b h_c h_p h_q h_σ hn]
  have hterm :
      ∀ j ∈ Finset.Icc (k + 1) β,
        (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q))) ≤ C * σ ^ 2 := by
    intro j hj
    have hj_bounds : k + 1 ≤ j ∧ j ≤ β := by
      simpa [Finset.mem_Icc] using hj
    have hj_real_pos : 0 < (j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos _) hj_bounds.1)
    have hscaled_floor_lt :
        (1 - δ / 2) * (β : ℝ) < (j : ℝ) := by
      have hfloor_lt :
          (1 - δ / 2) * (β : ℝ) < (k + 1 : ℝ) := by
        simpa [k, leftScaledComparisonIndex] using
          (Nat.lt_floor_add_one ((1 - δ / 2) * (β : ℝ)))
      exact lt_of_lt_of_le hfloor_lt (by exact_mod_cast hj_bounds.1)
    have hcomparison_le :
        (((1 - δ / 2) / 2) : ℝ) * optimalIndexProfile b c p q σ n ≤ (j : ℝ) := by
      have haux :
          (((1 - δ / 2) / 2) : ℝ) * optimalIndexProfile b c p q σ n ≤
            (1 - δ / 2) * (β : ℝ) := by
        nlinarith [hprofile_le_twoβ]
      exact le_trans haux (le_of_lt hscaled_floor_lt)
    have hscaled_pos :
        0 <
          (((1 - δ / 2) / 2) : ℝ) * optimalIndexProfile b c p q σ n := by
      have hcompFactor_pos : 0 < (((1 - δ / 2) / 2) : ℝ) := by
        linarith
      exact mul_pos hcompFactor_pos hprofile_pos
    have hnegpow_le :
        (j : ℝ) ^ (-(p + q)) ≤
          ((((1 - δ / 2) / 2) : ℝ) * optimalIndexProfile b c p q σ n) ^ (-(p + q)) := by
      exact
        Real.rpow_le_rpow_of_nonpos hscaled_pos hcomparison_le (by linarith)
    have hsignal_le :
        b * c * (j : ℝ) ^ (-(p + q)) ≤
          b * c * ((((1 - δ / 2) / 2) : ℝ) * optimalIndexProfile b c p q σ n) ^ (-(p + q)) := by
      gcongr
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn
    -- Each buffered-window term is controlled by the comparison profile scale.
    calc
      (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q)))
          ≤
        (n : ℝ) *
          (b * c * ((((1 - δ / 2) / 2) : ℝ) * optimalIndexProfile b c p q σ n) ^ (-(p + q))) := by
            gcongr
      _ = (n : ℝ) * (C * ((σ ^ 2) / (n : ℝ))) := by rw [hC_signal]
      _ = C * σ ^ 2 := by
            field_simp [hn_ne]
  have hsum_le :
      Finset.sum (Finset.Icc (k + 1) β)
          (fun j ↦ (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q)))) ≤
        Finset.sum (Finset.Icc (k + 1) β) (fun _ ↦ C * σ ^ 2) :=
    Finset.sum_le_sum fun j hj ↦ hterm j hj
  have hconst :
      Finset.sum (Finset.Icc (k + 1) β) (fun _ ↦ C * σ ^ 2) =
        (((β - k : ℕ) : ℝ) * (C * σ ^ 2)) := by
    have hcard : 1 + β - (k + 1) = β - k := by
      omega
    have hsum_const :
        Finset.sum (Finset.Icc (k + 1) β) (fun _ ↦ C * σ ^ 2) =
          (((Finset.Icc (k + 1) β).card : ℕ) : ℝ) * (C * σ ^ 2) := by
      simpa [nsmul_eq_mul] using
        (Finset.sum_eq_card_nsmul
          (s := Finset.Icc (k + 1) β)
          (f := fun _ : ℕ ↦ C * σ ^ 2)
          (b := C * σ ^ 2)
          (fun _ _ ↦ rfl))
    have hcard_nat : (Finset.Icc (k + 1) β).card = β + 1 - (k + 1) := by
      simp
    rw [hsum_const, hcard_nat]
    simp [hcard, mul_assoc, mul_left_comm, mul_comm]
  -- Sum the pointwise comparison term over the whole buffered window.
  calc
    (n : ℝ) *
        Finset.sum (Finset.Icc (k + 1) β) (fun j ↦ b * c * (j : ℝ) ^ (-(p + q)))
        =
      Finset.sum (Finset.Icc (k + 1) β)
        (fun j ↦ (n : ℝ) * (b * c * (j : ℝ) ^ (-(p + q)))) := by
            rw [Finset.mul_sum]
    _ ≤ Finset.sum (Finset.Icc (k + 1) β) (fun _ ↦ C * σ ^ 2) := hsum_le
    _ = (((β - k : ℕ) : ℝ) * (C * σ ^ 2)) := hconst
    _ = C * (((β - k : ℕ) : ℝ) * σ ^ 2) := by ring

/-- The cleared residual at the buffered cutoff satisfies the stated noise-window
envelope under the all-mode moment law. That law at sample size one is
incompatible with square-integrable noise by Bessel’s inequality. -/
private lemma leftScaledComparisonIndex_residualUpperEnvelopeSharp
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ δ ε : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (hε_pos : 0 < ε)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ∀ᶠ n in Filter.atTop,
      let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
      ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k ≤
        (1 + ε) * (((n - k : ℕ) : ℝ) * σ ^ 2) := by
  let v : ℕ → F := fun i ↦ ((S 1).leftBasis ((S 1).natIndex (h_length 1) i) : F)
  have hv : Orthonormal ℝ v := by
    have hnatIndex_inj : Function.Injective (fun i ↦ (S 1).natIndex (h_length 1) i) :=
      ((S 1).natIndex_strictMono (h_length 1)).injective
    rw [orthonormal_iff_ite]
    intro i j
    simpa [v, hnatIndex_inj.eq_iff] using
      (orthonormal_iff_ite.mp (S 1).leftBasis.orthonormal)
        ((S 1).natIndex (h_length 1) i)
        ((S 1).natIndex (h_length 1) j)
  exact False.elim <|
    (h_noise_memLp 1).false_of_constant_pos_orthonormal_secondMoment hv
      (show 0 < σ ^ 2 by positivity) (fun i ↦ by
        simpa [v] using h_noise_modeVariance 1 i)

/-- For fixed `δ ∈ (0, 1)` and `ε > 0`, the buffered cutoff satisfies the eventual
cleared residual upper envelope uniformly over admissible cutoffs below the
scaled benchmark, under the all-mode moment law and square-integrability. -/
private lemma leftScaledComparison_residualUpperEnvelopeSharp
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ δ ε : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (hε_pos : 0 < ε)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ∀ᶠ n in Filter.atTop,
      ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
        (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
        let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
        ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k ≤
          (1 + ε) * (((n - k : ℕ) : ℝ) * σ ^ 2) := by
  -- Ignore the quantified left competitor: the buffered upper envelope is a
  -- property of the fixed comparison index `kδ` alone.
  filter_upwards
    [leftScaledComparisonIndex_residualUpperEnvelopeSharp
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (δ := δ) (ε := ε)
      (η := η) (Rtsvd := Rtsvd) (h_b := h_b) (h_c := h_c) (h_p := h_p)
      (h_q := h_q) (h_σ := h_σ) (hδ_pos := hδ_pos) (hδ_lt_one := hδ_lt_one)
      (hε_pos := hε_pos) (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (h_optimalIndex_mem := h_optimalIndex_mem)] with n hn
  intro m hm_mem hm_scaled
  simpa using hn

/-- For a fixed `δ ∈ (0, 1)`, an eventual buffered residual upper envelope yields
a strictly better admissible GCV cutoff for each admissible cutoff below the
scaled benchmark, under the TSVD moment and decay laws. -/
lemma eventually_exists_lt_of_residualUpperEnvelope
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ δ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n)
    (h_upperEnvelope :
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in Filter.atTop,
          ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
            (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
            let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
            ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k ≤
              (1 + ε) * (((n - k : ℕ) : ℝ) * σ ^ 2)) :
    ∀ᶠ n in Filter.atTop,
      ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
        (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
        ∃ k ∈ TsvdGcv.gcvAdmissibleIndexSet n,
          TsvdGcv.expectedObjective μ K Rtsvd fTrue η n k <
            TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m := by
  let gain : ℝ := 1 + (1 - δ / 2) ^ (-(p + q))
  have hpq_pos : 0 < p + q := by
    linarith
  have hbase_pos : 0 < 1 - δ / 2 := by
    linarith
  have hbase_lt_one : 1 - δ / 2 < 1 := by
    linarith
  have hgain_gt_two : 2 < gain := by
    -- The buffered signal gain exceeds the plain noise coefficient because the
    -- base lies strictly between `0` and `1` and the exponent is negative.
    dsimp [gain]
    have hpow_gt_one :
        1 < (1 - δ / 2) ^ (-(p + q)) := by
      exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hbase_pos hbase_lt_one (by linarith)
    linarith
  let ε0 : ℝ := (gain - 2) / 4
  let C : ℝ := 1 + ε0
  let θ : ℝ := (gain - 2 * C) / (2 * C)
  have hε0_pos : 0 < ε0 := by
    dsimp [ε0]
    linarith
  have hC_pos : 0 < C := by
    dsimp [C]
    linarith
  have htwoC_lt_gain : 2 * C < gain := by
    dsimp [C, ε0]
    linarith
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    positivity
  have hcoeff : C * (2 + θ) < gain := by
    -- Choose `θ` so the abstract quotient comparison lemma closes with slack.
    have hθ_formula : C * (2 + θ) = C + gain / 2 := by
      dsimp [θ]
      field_simp [hC_pos.ne']
      ring
    rw [hθ_formula]
    nlinarith [htwoC_lt_gain]
  have h_buffered :
      ∀ᶠ n in Filter.atTop,
        ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
          (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
          let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
          k ∈ TsvdGcv.gcvAdmissibleIndexSet n ∧
            m < k ∧
            k < optimalIndex b c p q σ n ∧
            0 < (optimalIndex b c p q σ n : ℝ) - k :=
    leftScaledComparisonIndex_eventually_mem_and_between
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (δ := δ)
      (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
      (hδ_pos := hδ_pos) (hδ_lt_one := hδ_lt_one)
      (h_optimalIndex_mem := h_optimalIndex_mem)
  have h_gapLower :
      ∀ᶠ n in Filter.atTop,
        ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
          (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
          let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
          gain * ((k - m : ℕ) : ℝ) * σ ^ 2 +
              ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k ≤
            ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n m := by
    filter_upwards [h_buffered, h_optimalIndex_mem] with n hn_buffered hβ_mem
    intro m hm_mem hm_scaled
    let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
    obtain ⟨_hk_mem, hm_lt_k, _hk_lt_beta, _hk_gap_pos⟩ := hn_buffered hm_mem hm_scaled
    -- Reuse the sharpened residual-gap lower bound in the exact `gain` spelling
    -- chosen above.
    simpa [gain, k] using
      leftScaledComparison_residualGapLowerBound
        (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
        (b := b) (c := c) (p := p) (q := q) (σ := σ) (δ := δ) (η := η)
        (Rtsvd := Rtsvd) (n := n) (m := m)
        (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
        (hδ_pos := hδ_pos) (hδ_lt_one := hδ_lt_one)
        (h_noise_memLp := h_noise_memLp)
        (h_noise_meanZero := h_noise_meanZero)
        (h_noise_modeVariance := h_noise_modeVariance)
        (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
        (h_tsvd := h_tsvd) hm_lt_k hβ_mem
  have h_upper :
      ∀ᶠ n in Filter.atTop,
        ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
          (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
          let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
          ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k ≤
            C * (((n - k : ℕ) : ℝ) * σ ^ 2) := by
    simpa [C] using h_upperEnvelope ε0 hε0_pos
  have h_betaGapRatio :
      ∀ᶠ n in Filter.atTop,
        (optimalIndex b c p q σ n : ℝ) ≤
          θ * (((n - optimalIndex b c p q σ n : ℕ) : ℝ)) := by
    let r : ℝ := θ / (1 + θ)
    have hr_pos : 0 < r := by
      dsimp [r]
      positivity
    have hratio_dist :
        ∀ᶠ n in Filter.atTop,
          dist (optimalIndexProfile b c p q σ n / (n : ℝ)) 0 < r :=
      (Metric.tendsto_nhds.1
        (optimalIndexProfile_div_dataSize_tendsto_zero b c p q σ h_b h_c h_p h_q h_σ))
        r hr_pos
    filter_upwards [hratio_dist, h_optimalIndex_mem, Filter.Ici_mem_atTop 1] with n hn_ratio hβ_mem hn_one
    let β : ℕ := optimalIndex b c p q σ n
    have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast hn_one
    have hprofile_pos0 : 0 ≤ optimalIndexProfile b c p q σ n := by
      rw [optimalIndexProfile_def]
      positivity
    have hprofile_nonneg : 0 ≤ optimalIndexProfile b c p q σ n / (n : ℝ) := by
      positivity
    have hratio_abs :
        |optimalIndexProfile b c p q σ n| / (n : ℝ) < r := by
      simpa [Real.dist_eq, abs_of_nonneg hn_pos.le] using hn_ratio
    have hprofile_small :
        optimalIndexProfile b c p q σ n / (n : ℝ) < r := by
      have habs_eq :
          |optimalIndexProfile b c p q σ n| / (n : ℝ) =
            optimalIndexProfile b c p q σ n / (n : ℝ) := by
        rw [abs_of_nonneg hprofile_pos0]
      simpa [habs_eq] using hratio_abs
    have hβ_lt :
        β < n := (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n β).1 hβ_mem |>.2
    have hβ_le_profile : (β : ℝ) ≤ optimalIndexProfile b c p q σ n := by
      dsimp [β]
      rw [optimalIndex_def]
      simpa only [optimalIndexProfile_def] using (Nat.floor_le hprofile_pos0)
    have hβ_frac :
        (β : ℝ) / (n : ℝ) < r := by
      exact lt_of_le_of_lt (by gcongr) hprofile_small
    have hβ_gap :
        (β : ℝ) ≤ θ * (((n - β : ℕ) : ℝ)) := by
      have hβ_le_n : β ≤ n := Nat.le_of_lt hβ_lt
      have hgap_eq : (((n - β : ℕ) : ℝ)) = (n : ℝ) - (β : ℝ) := by
        simpa using (Nat.cast_sub hβ_le_n : ((n - β : ℕ) : ℝ) = (n : ℝ) - (β : ℝ))
      have hβ_le_frac : (β : ℝ) ≤ r * (n : ℝ) := by
        have hβ_lt_mul : (β : ℝ) < r * (n : ℝ) := by
          have := (div_lt_iff₀ hn_pos).mp hβ_frac
          nlinarith
        exact le_of_lt hβ_lt_mul
      dsimp [r] at hβ_le_frac
      rw [hgap_eq]
      have hθ1_pos : 0 < 1 + θ := by linarith
      have hscaled :
          (β : ℝ) * (1 + θ) ≤ θ * (n : ℝ) := by
        have hscaled' := mul_le_mul_of_nonneg_right hβ_le_frac hθ1_pos.le
        have hcancel :
            (1 + θ) * (θ / (1 + θ)) = θ := by
          field_simp [hθ1_pos.ne']
        simpa [mul_assoc, mul_left_comm, mul_comm, hcancel] using hscaled'
      nlinarith [hscaled]
    simpa [β] using hβ_gap
  have h_stepRatio :
      ∀ᶠ n in Filter.atTop,
        ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
          (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
          let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
          ((k - m : ℕ) : ℝ) ≤ θ * (((n - k : ℕ) : ℝ)) := by
    filter_upwards [h_buffered, h_betaGapRatio] with n hn_buffered hβ_gap
    intro m hm_mem hm_scaled
    let β : ℕ := optimalIndex b c p q σ n
    let k : ℕ := leftScaledComparisonIndex δ β
    obtain ⟨_hk_mem, hm_lt_k, hk_lt_beta, _hk_gap_pos⟩ := hn_buffered hm_mem hm_scaled
    have hk_le_beta : k ≤ β := Nat.le_of_lt hk_lt_beta
    have hd_le_beta : (((k - m : ℕ) : ℝ)) ≤ (β : ℝ) := by
      have hnat : k - m ≤ β := le_trans (Nat.sub_le k m) hk_le_beta
      exact_mod_cast hnat
    have hgap_mono : (((n - β : ℕ) : ℝ)) ≤ (((n - k : ℕ) : ℝ)) := by
      exact_mod_cast (Nat.sub_le_sub_left hk_le_beta n)
    -- The buffered comparison window is bounded by the whole benchmark size,
    -- and the benchmark itself is eventually negligible relative to the gap.
    calc
      (((k - m : ℕ) : ℝ)) ≤ (β : ℝ) := hd_le_beta
      _ ≤ θ * (((n - β : ℕ) : ℝ)) := by simpa [β] using hβ_gap
      _ ≤ θ * (((n - k : ℕ) : ℝ)) := by gcongr
  filter_upwards [h_buffered, h_gapLower, h_upper, h_stepRatio] with n hn_buffered hn_gap hn_upper hn_step
  intro m hm_mem hm_scaled
  let k := leftScaledComparisonIndex δ (optimalIndex b c p q σ n)
  obtain ⟨hk_mem, hm_lt_k, _hk_lt_beta, _hk_gap_pos⟩ := hn_buffered hm_mem hm_scaled
  have hm_lt_n : m < n := (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n m).1 hm_mem |>.2
  have hk_lt_n : k < n := (TsvdGcv.mem_gcvAdmissibleIndexSet_iff n k).1 hk_mem |>.2
  have hresk_nonneg :
      0 ≤ ((n : ℝ) ^ 2) * expectedResidualObjective μ K Rtsvd fTrue η n k := by
    exact mul_nonneg (by positivity)
      (expectedResidualObjective_nonneg μ K Rtsvd fTrue η n k)
  have hd_pos : 0 < (((k - m : ℕ) : ℝ)) := by
    exact_mod_cast (Nat.sub_pos_of_lt hm_lt_k)
  have hgapk_pos : 0 < (((n - k : ℕ) : ℝ)) := by
    exact_mod_cast (Nat.sub_pos_of_lt hk_lt_n)
  have hgapm_eq :
      (((n - m : ℕ) : ℝ)) = (((n - k : ℕ) : ℝ)) + (((k - m : ℕ) : ℝ)) := by
    have hnat : n - m = (n - k) + (k - m) := by
      omega
    exact_mod_cast hnat
  have hstrict :
      TsvdGcv.expectedObjective μ K Rtsvd fTrue η n k <
        TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m := by
    -- Rewrite both GCV values to the common residual-over-gap quotient form and
    -- apply the abstract quotient comparison lemma.
    rw [expectedObjective_eq_gapResidualQuotient
      (μ := μ) (K := K) (Rtsvd := Rtsvd) (fTrue := fTrue) (η := η) (hm_lt := hk_lt_n),
      expectedObjective_eq_gapResidualQuotient
        (μ := μ) (K := K) (Rtsvd := Rtsvd) (fTrue := fTrue) (η := η) (hm_lt := hm_lt_n)]
    have hcore :=
      strictComparison_of_gapResidualBounds
        (hσ_pos := h_σ)
        (hd_pos := hd_pos)
        (hgapk_pos := hgapk_pos)
        (hresk_nonneg := hresk_nonneg)
        (hθ_nonneg := le_of_lt hθ_pos)
        (h_upper := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hn_upper hm_mem hm_scaled)
        (h_gap := hn_gap hm_mem hm_scaled)
        (h_stepRatio := hn_step hm_mem hm_scaled)
        (h_coeff := hcoeff)
    simpa [C, k, hgapm_eq]
      using hcore
  exact ⟨k, hk_mem, hstrict⟩

/-- For a fixed `δ ∈ (0, 1)`, every admissible cutoff below the scaled benchmark
eventually admits a strictly better GCV cutoff under the TSVD moment and decay
laws. Square-integrability and the all-mode moment law give the buffered upper
envelope through their incompatibility at sample size one. -/
lemma eventually_exists_lt_of_le_scaledOptimalIndex
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ δ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ∀ᶠ n in Filter.atTop,
      ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
        (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
        ∃ k ∈ TsvdGcv.gcvAdmissibleIndexSet n,
          TsvdGcv.expectedObjective μ K Rtsvd fTrue η n k <
            TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m := by
  -- Apply the conditional quotient comparison with the buffered residual envelope.
  exact
    eventually_exists_lt_of_residualUpperEnvelope
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (δ := δ) (η := η)
      (Rtsvd := Rtsvd) (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q)
      (h_σ := h_σ) (hδ_pos := hδ_pos) (hδ_lt_one := hδ_lt_one)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (h_optimalIndex_mem := h_optimalIndex_mem)
      (h_upperEnvelope := by
        intro ε hε_pos
        exact
          leftScaledComparison_residualUpperEnvelopeSharp
            (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
            (b := b) (c := c) (p := p) (q := q) (σ := σ) (δ := δ) (ε := ε)
            (η := η) (Rtsvd := Rtsvd)
            (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q) (h_σ := h_σ)
            (hδ_pos := hδ_pos) (hδ_lt_one := hδ_lt_one) (hε_pos := hε_pos)
            (h_noise_memLp := h_noise_memLp)
            (h_noise_meanZero := h_noise_meanZero)
            (h_noise_modeVariance := h_noise_modeVariance)
            (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
            (h_tsvd := h_tsvd) (h_optimalIndex_mem := h_optimalIndex_mem))

/-- For each fixed `δ ∈ (0, 1)`, under the TSVD moment and decay laws and eventual
admissibility of the benchmark, an eventually GCV-optimal cutoff family
is eventually at least `(1 - δ)` times the benchmark. -/
lemma IsOptimalFamilyEventually.eventually_scaledOptimalIndex_le
    (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H)
    (b c p q σ δ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mV : ℕ → ℕ)
    (h_b : 0 < b)
    (h_c : 0 < c)
    (h_p : 1 < p)
    (h_q : 1 < q)
    (h_σ : 0 < σ)
    (hδ_pos : 0 < δ)
    (hδ_lt_one : δ < 1)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_gcvOptimal : TsvdGcv.IsOptimalFamilyEventually μ K Rtsvd fTrue η mV)
    (h_optimalIndex_mem :
      ∀ᶠ n in Filter.atTop, optimalIndex b c p q σ n ∈ TsvdGcv.gcvAdmissibleIndexSet n) :
    ∀ᶠ n in Filter.atTop,
      (1 - δ) * (optimalIndex b c p q σ n : ℝ) ≤ (mV n : ℝ) := by
  have h_mem :
      ∀ᶠ n in Filter.atTop, mV n ∈ TsvdGcv.gcvAdmissibleIndexSet n :=
    TsvdGcv.IsOptimalFamilyEventually.eventually_mem h_gcvOptimal
  have h_min :
      ∀ᶠ n in Filter.atTop,
        IsMinOn
          (TsvdGcv.expectedObjective μ K Rtsvd fTrue η n)
          (TsvdGcv.gcvAdmissibleIndexSet n)
          (mV n) :=
    TsvdGcv.IsOptimalFamilyEventually.eventually_isMinOn h_gcvOptimal
  have h_strict :
      ∀ᶠ n in Filter.atTop,
        ∀ {m : ℕ}, m ∈ TsvdGcv.gcvAdmissibleIndexSet n →
          (m : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) →
          ∃ k ∈ TsvdGcv.gcvAdmissibleIndexSet n,
            TsvdGcv.expectedObjective μ K Rtsvd fTrue η n k <
              TsvdGcv.expectedObjective μ K Rtsvd fTrue η n m :=
    eventually_exists_lt_of_le_scaledOptimalIndex
      (μ := μ) (K := K) (S := S) (h_length := h_length) (fTrue := fTrue)
      (b := b) (c := c) (p := p) (q := q) (σ := σ) (δ := δ) (η := η)
      (Rtsvd := Rtsvd) (h_b := h_b) (h_c := h_c) (h_p := h_p) (h_q := h_q)
      (h_σ := h_σ) (hδ_pos := hδ_pos) (hδ_lt_one := hδ_lt_one)
      (h_noise_memLp := h_noise_memLp)
      (h_noise_meanZero := h_noise_meanZero)
      (h_noise_modeVariance := h_noise_modeVariance)
      (h_singularDecay := h_singularDecay) (h_fourierDecay := h_fourierDecay)
      (h_tsvd := h_tsvd) (h_optimalIndex_mem := h_optimalIndex_mem)
  -- Eventual minimality excludes each admissible cutoff with a strictly better competitor.
  filter_upwards [h_mem, h_min, h_strict] with n hn_mem hn_min hn_strict
  have hmin_compare :
      ∀ y ∈ TsvdGcv.gcvAdmissibleIndexSet n,
        TsvdGcv.expectedObjective μ K Rtsvd fTrue η n (mV n) ≤
          TsvdGcv.expectedObjective μ K Rtsvd fTrue η n y := by
    -- Unpack the eventual minimizer witness once before applying the strict
    -- left-scaled competitor.
    simpa [isMinOn_iff] using hn_min
  by_contra h_not_lower
  have hm_scaled :
      (mV n : ℝ) ≤ (1 - δ) * (optimalIndex b c p q σ n : ℝ) := by
    linarith
  obtain ⟨k, hk_mem, hk_lt⟩ := hn_strict hn_mem hm_scaled
  have h_le :
      TsvdGcv.expectedObjective μ K Rtsvd fTrue η n (mV n) ≤
        TsvdGcv.expectedObjective μ K Rtsvd fTrue η n k :=
    hmin_compare k hk_mem
  linarith

end

end TsvdGcv
