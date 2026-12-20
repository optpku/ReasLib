/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.FilterBias
public import ReasLib.Analysis.InverseProblems.Regularization
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Convergence of spectral filter reconstruction

A parameter choice with vanishing noise amplification yields convergence to the
kernel-orthogonal range inverse under pointwise convergence and uniform boundedness
of the spectral multipliers. The proof covers both finite and infinite singular systems.
-/

public section

noncomputable section

open Filter
open scoped Topology BigOperators ENNReal

namespace ContinuousLinearMap.SingularSystem

universe u v w

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/-- A filter reconstruction family is linear when each filter has a uniform bound on
`|w α (s ^ 2) / s|` for positive `s`. -/
theorem reconstructionFamily_isLinear
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C) :
    FilterRegularization.IsLinear ℝ (fun α g ↦ S.reconstructionFamily w h_bound α g) := by
  -- Use the bundled reconstruction family as the continuous-linear-map witness.
  simpa using
    FilterRegularization.IsLinear.ofContinuousLinearMapFamily
      (S.reconstructionFamily w h_bound)

/-- Once the stagewise head approximation, data-tail estimate, and
finite-head exact-data estimate all decay geometrically, the exact-data reconstructions converge to
`(K.kerOrthogonalEquivRange.symm g : H₁)`. -/
private theorem exactDataConvergesAlongChoice
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αChoice : ℝ → ι)
    (g : K.range) (δSeq : ℕ → ℝ) (xSeq : ℕ → K.kerᗮ)
    (happrox :
      ∀ n, ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xSeq n : H₁)‖ ≤ (1 / 4 : ℝ) ^ n)
    (hdata :
      ∀ n, ‖(g : H₂) - K (xSeq n : H₁)‖ ≤ δSeq n)
    (hnormSeq :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δSeq n))‖ * δSeq n ≤
          (1 / 4 : ℝ) ^ n)
    (hhead :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δSeq n)) (K (xSeq n : H₁)) -
            (xSeq n : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n) :
    Tendsto
      (fun n ↦ S.reconstructionFamily w h_bound (αChoice (δSeq n)) (g : H₂))
      atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  have hpow :
      Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    -- The geometric error scale decays to `0`.
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hthreePow :
      Tendsto (fun n : ℕ ↦ (3 : ℝ) * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    -- The sum of the three geometric error terms still decays to `0`.
    simpa using (tendsto_const_nhds.mul hpow)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hthreePow ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  let Rn := S.reconstructionFamily w h_bound (αChoice (δSeq n))
  have hsplit :
      ‖Rn (g : H₂) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
        ‖Rn (g : H₂) - Rn (K (xSeq n : H₁))‖ +
          ‖Rn (K (xSeq n : H₁)) - (xSeq n : H₁)‖ +
            ‖(xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
    -- Compare the exact-data reconstruction with the finite head `xSeq n`.
    have hdecomp :
        Rn (g : H₂) - (K.kerOrthogonalEquivRange.symm g : H₁) =
          (Rn (g : H₂) - Rn (K (xSeq n : H₁))) +
            ((Rn (K (xSeq n : H₁)) - (xSeq n : H₁)) +
              ((xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁))) := by
      simp [Rn, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    rw [hdecomp]
    calc
      ‖(Rn (g : H₂) - Rn (K (xSeq n : H₁))) +
          ((Rn (K (xSeq n : H₁)) - (xSeq n : H₁)) +
            ((xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)))‖
          ≤ ‖Rn (g : H₂) - Rn (K (xSeq n : H₁))‖ +
              ‖(Rn (K (xSeq n : H₁)) - (xSeq n : H₁)) +
                ((xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁))‖ := by
            exact norm_add_le _ _
      _ ≤ ‖Rn (g : H₂) - Rn (K (xSeq n : H₁))‖ +
            (‖Rn (K (xSeq n : H₁)) - (xSeq n : H₁)‖ +
              ‖(xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖) := by
            gcongr
            exact norm_add_le _ _
      _ = ‖Rn (g : H₂) - Rn (K (xSeq n : H₁))‖ +
            ‖Rn (K (xSeq n : H₁)) - (xSeq n : H₁)‖ +
              ‖(xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
            ring
  have htail :
      ‖Rn (g : H₂) - Rn (K (xSeq n : H₁))‖ ≤ (1 / 4 : ℝ) ^ n := by
    -- The data-tail term is controlled by the operator norm times the chosen tail radius.
    calc
      ‖Rn (g : H₂) - Rn (K (xSeq n : H₁))‖
          ≤ ‖Rn‖ * ‖(g : H₂) - K (xSeq n : H₁)‖ := by
            simpa only [dist_eq_norm, Rn] using
              (S.reconstructionFamily w h_bound (αChoice (δSeq n))).dist_le_opNorm (g : H₂) (K (xSeq n : H₁))
      _ ≤ ‖Rn‖ * δSeq n := by
            exact mul_le_mul_of_nonneg_left (hdata n) (norm_nonneg _)
      _ ≤ (1 / 4 : ℝ) ^ n := hnormSeq n
  have happrox' :
      ‖(xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤ (1 / 4 : ℝ) ^ n := by
    simpa [norm_sub_rev] using happrox n
  have hsumBound :
      ‖Rn (g : H₂) - Rn (K (xSeq n : H₁))‖ +
          ‖Rn (K (xSeq n : H₁)) - (xSeq n : H₁)‖ +
            ‖(xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n := by
    -- Bound each of the three pieces by the geometric stage tolerance.
    exact add_le_add (add_le_add htail (hhead n)) happrox'
  calc
    dist (Rn (g : H₂)) (K.kerOrthogonalEquivRange.symm g : H₁)
        = ‖Rn (g : H₂) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
          rw [dist_eq_norm]
    _ ≤ ‖Rn (g : H₂) - Rn (K (xSeq n : H₁))‖ +
          ‖Rn (K (xSeq n : H₁)) - (xSeq n : H₁)‖ +
            ‖(xSeq n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := hsplit
    _ ≤ (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n := hsumBound
    _ = (3 : ℝ) * (1 / 4 : ℝ) ^ n := by ring
    _ < ε := by
          have hN' := hN n hn
          simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg, mul_nonneg] using hN'

/-- The final exact-data convergence argument only needs the three
stagewise norm bounds that appear in the triangle inequality. -/
private theorem exactDataConvergesFromNormalizedSchedule
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αStage : ℕ → ι) (g : K.range) (xStage : ℕ → K.kerᗮ)
    (happrox :
      ∀ n, ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xStage n : H₁)‖ ≤ (1 / 4 : ℝ) ^ n)
    (htail :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αStage n) (g : H₂) -
            S.reconstructionFamily w h_bound (αStage n) (K (xStage n : H₁))‖ ≤
          (1 / 4 : ℝ) ^ n)
    (hhead :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αStage n) (K (xStage n : H₁)) -
            (xStage n : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n) :
    Tendsto
      (fun n ↦ S.reconstructionFamily w h_bound (αStage n) (g : H₂))
      atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  have hpow :
      Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    -- The geometric stage tolerance decays to `0`.
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hthreePow :
      Tendsto (fun n : ℕ ↦ (3 : ℝ) * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    -- Summing the three geometric error terms preserves convergence to `0`.
    simpa using (tendsto_const_nhds.mul hpow)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hthreePow ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  let Rn := S.reconstructionFamily w h_bound (αStage n)
  have hsplit :
      ‖Rn (g : H₂) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
        ‖Rn (g : H₂) - Rn (K (xStage n : H₁))‖ +
          ‖Rn (K (xStage n : H₁)) - (xStage n : H₁)‖ +
            ‖(xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
    -- Compare the exact-data reconstruction with the finite head `xStage n`.
    have hdecomp :
        Rn (g : H₂) - (K.kerOrthogonalEquivRange.symm g : H₁) =
          (Rn (g : H₂) - Rn (K (xStage n : H₁))) +
            ((Rn (K (xStage n : H₁)) - (xStage n : H₁)) +
              ((xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁))) := by
      simp [Rn, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    rw [hdecomp]
    calc
      ‖(Rn (g : H₂) - Rn (K (xStage n : H₁))) +
          ((Rn (K (xStage n : H₁)) - (xStage n : H₁)) +
            ((xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)))‖
          ≤ ‖Rn (g : H₂) - Rn (K (xStage n : H₁))‖ +
              ‖(Rn (K (xStage n : H₁)) - (xStage n : H₁)) +
                ((xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁))‖ := by
            exact norm_add_le _ _
      _ ≤ ‖Rn (g : H₂) - Rn (K (xStage n : H₁))‖ +
            (‖Rn (K (xStage n : H₁)) - (xStage n : H₁)‖ +
              ‖(xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖) := by
            gcongr
            exact norm_add_le _ _
      _ = ‖Rn (g : H₂) - Rn (K (xStage n : H₁))‖ +
            ‖Rn (K (xStage n : H₁)) - (xStage n : H₁)‖ +
              ‖(xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
            ring
  have happrox' :
      ‖(xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤ (1 / 4 : ℝ) ^ n := by
    simpa [norm_sub_rev] using happrox n
  have hsumBound :
      ‖Rn (g : H₂) - Rn (K (xStage n : H₁))‖ +
          ‖Rn (K (xStage n : H₁)) - (xStage n : H₁)‖ +
            ‖(xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n := by
    -- Bound the three triangle-inequality pieces by the geometric stage tolerance.
    exact add_le_add (add_le_add (htail n) (hhead n)) happrox'
  calc
    dist (Rn (g : H₂)) (K.kerOrthogonalEquivRange.symm g : H₁)
        = ‖Rn (g : H₂) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
          rw [dist_eq_norm]
    _ ≤ ‖Rn (g : H₂) - Rn (K (xStage n : H₁))‖ +
          ‖Rn (K (xStage n : H₁)) - (xStage n : H₁)‖ +
            ‖(xStage n : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := hsplit
    _ ≤ (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n := hsumBound
    _ = (3 : ℝ) * (1 / 4 : ℝ) ^ n := by ring
    _ < ε := by
          have hN' := hN n hn
          simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg, mul_nonneg] using hN'

/-- The norm-product hypothesis can be converted into a concrete
right-neighborhood interval `(0, u)`. -/
private theorem normProductRadius
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αChoice : ℝ → ι)
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u > 0, ∀ ⦃δ : ℝ⦄, δ ∈ Set.Ioo 0 u →
      ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ ≤ ε := by
  let U : Set ℝ :=
    {δ | ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ < ε}
  have hU : U ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    -- Recast the convergence-to-zero hypothesis as membership in an upper-radius neighborhood.
    change
      ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ < ε
    exact (tendsto_order.1 h_norm).2 ε hε
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hU with ⟨u, hu, hsubset⟩
  refine ⟨u, hu, ?_⟩
  intro δ hδ
  exact (hsubset hδ).le

/-- The geometric choice `δ_n = (1 / 2)^n` tends to `0` through
positive radii. -/
private theorem geometricChoiceTendstoWithinZero :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  have hpow :
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) := by
    -- The geometric radii converge to `0` in the ordinary topology.
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- Upgrade the ordinary limit to a right-sided limit using positivity of every term.
  refine
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) hpow ?_
  exact Filter.Eventually.of_forall fun n ↦ by
    change 0 < (1 / 2 : ℝ) ^ n
    exact pow_pos (by norm_num) n

/-- The norm-product hypothesis yields a concrete positive parameter
sequence whose norm products already satisfy the geometric target bounds. -/
private theorem existsNormControlledChoiceSequence
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αChoice : ℝ → ι)
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    ∃ δSeq : ℕ → ℝ,
      (∀ n, 0 < δSeq n) ∧
      Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0)) ∧
      (∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δSeq n))‖ * δSeq n ≤
          (1 / 4 : ℝ) ^ n) := by
  choose u huPos huBound using
    fun n ↦
      normProductRadius
        S w h_bound αChoice h_norm (hε := by
          exact pow_pos (by norm_num : (0 : ℝ) < 1 / 4) n)
  let δSeq : ℕ → ℝ := fun n ↦ min ((1 / 2 : ℝ) ^ n) (u n / 2)
  have hδPos : ∀ n, 0 < δSeq n := by
    intro n
    -- Both comparison radii are positive, so their minimum is positive.
    dsimp [δSeq]
    refine lt_min ?_ ?_
    · positivity
    · have hu : 0 < u n := huPos n
      linarith
  have hδNorm : ∀ n,
      ‖S.reconstructionFamily w h_bound (αChoice (δSeq n))‖ * δSeq n ≤
        (1 / 4 : ℝ) ^ n := by
    intro n
    have hmem : δSeq n ∈ Set.Ioo 0 (u n) := by
      -- The chosen parameter lies inside the norm-product radius returned for stage `n`.
      constructor
      · exact hδPos n
      · calc
          δSeq n ≤ u n / 2 := by
            dsimp [δSeq]
            exact min_le_right _ _
          _ < u n := by
            linarith [huPos n]
    exact huBound n hmem
  have hδToZero : Tendsto δSeq atTop (𝓝 (0 : ℝ)) := by
    -- The norm-controlled parameters are squeezed by the geometric reference radii.
    refine squeeze_zero (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
      (fun n ↦ le_of_lt (hδPos n)) ?_ ?_
    · intro n
      dsimp [δSeq]
      exact min_le_left _ _
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδWithin : ∀ᶠ n : ℕ in atTop, δSeq n ∈ Set.Ioi 0 := by
    -- Positivity of every chosen parameter upgrades the ordinary limit to a right-sided one.
    exact Filter.Eventually.of_forall fun n ↦ hδPos n
  refine ⟨δSeq, hδPos, ?_, hδNorm⟩
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δSeq hδToZero hδWithin

/-- One exact-data stage should simultaneously approximate the
range pseudoinverse, control the pure tail perturbation, control the finite-head exact-data
reconstruction error, and satisfy the norm-product bound. -/
private theorem exactDataStageFiniteLength
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) {ε : ℝ} (hε : 0 < ε)
    (h_length : S.length ≠ ⊤) :
    ∃ δ > 0, ∃ x : K.kerᗮ,
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (x : H₁)‖ ≤ ε ∧
      ‖S.reconstructionFamily w h_bound (αChoice δ) (g : H₂) -
          S.reconstructionFamily w h_bound (αChoice δ) (K (x : H₁))‖ ≤ ε ∧
      ‖S.reconstructionFamily w h_bound (αChoice δ) (K (x : H₁)) - (x : H₁)‖ ≤ ε ∧
      ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ ≤ ε := by
  classical
  have hFinite : (Set.univ : Set S.Index).Finite :=
    Set.finite_univ_iff.mpr (S.finiteIndexOfLengthNeTop h_length)
  let F : Finset S.Index := hFinite.toFinset
  have hF (j : S.Index) : j ∈ F := hFinite.mem_toFinset.mpr (Set.mem_univ j)
  let x : K.kerᗮ := K.kerOrthogonalEquivRange.symm g
  let pinv : H₁ := (K.kerOrthogonalEquivRange.symm g : H₁)
  let B : ℝ := ε / max ‖pinv‖ 1
  have hBpos : 0 < B := by
    -- The finite-head bias radius can use a fixed positive tolerance because `max ‖pinv‖ 1 > 0`.
    have hmax : 0 < max ‖pinv‖ 1 := by
      exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact div_pos hε hmax
  have hB0 : 0 ≤ B := hBpos.le
  obtain ⟨uBias, huBiasPos, huBias⟩ :=
    exists_finiteSupportBias_radius S w lα αChoice h_choice h_pointwise F hBpos
  obtain ⟨uNorm, huNormPos, huNorm⟩ :=
    normProductRadius S w h_bound αChoice h_norm hε
  let δ : ℝ := min (uBias / 2) (uNorm / 2)
  have hδPos : 0 < δ := by
    -- Halving both admissible radii keeps the chosen parameter positive.
    dsimp [δ]
    refine lt_min ?_ ?_
    · linarith
    · linarith
  have hδBias : δ ∈ Set.Ioo 0 uBias := by
    -- The chosen parameter stays inside the finite-head bias radius.
    constructor
    · exact hδPos
    · calc
        δ ≤ uBias / 2 := by
          dsimp [δ]
          exact min_le_left _ _
        _ < uBias := by
          linarith
  have hδNorm : δ ∈ Set.Ioo 0 uNorm := by
    -- The same parameter also stays inside the norm-product radius.
    constructor
    · exact hδPos
    · calc
        δ ≤ uNorm / 2 := by
          dsimp [δ]
          exact min_le_right _ _
        _ < uNorm := by
          linarith
  have hmap :
      K (x : H₁) = (g : H₂) := by
    -- Taking `x` to be the range pseudoinverse removes the transport term exactly.
    simpa only [K.kerOrthogonalRangeRestrict_apply, x] using
      congrArg (fun y : K.range ↦ (y : H₂)) (K.kerOrthogonalEquivRange_symm_apply g)
  have hBiasAll :
      ∀ j : S.Index, |w (αChoice δ) (S.singularValue j ^ 2) - 1| ≤ B := by
    intro j
    -- Finite singular length lets us ask for the bias bound on the whole index set at once.
    exact huBias hδBias j (hF j)
  have hheadRaw :
      ‖S.reconstructionFamily w h_bound (αChoice δ) (g : H₂) - pinv‖ ≤
        B * ‖pinv‖ := by
    -- With exact data and full finite support, only the uniform bias multiplier remains.
    simpa [pinv] using
      norm_exactDataError_le
        S w h_bound g (αChoice δ) B hB0 hBiasAll
  have hBmul : B * ‖pinv‖ ≤ ε := by
    -- The fixed normalization `max ‖pinv‖ 1` makes the bias contribution at most `ε`.
    calc
      B * ‖pinv‖ ≤ B * max ‖pinv‖ 1 := by
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hB0
      _ = (ε / max ‖pinv‖ 1) * max ‖pinv‖ 1 := by
        rfl
      _ = ε := by
        have hmax : max ‖pinv‖ 1 ≠ 0 := by
          have hmaxpos : 0 < max ‖pinv‖ 1 := by
            exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          exact ne_of_gt hmaxpos
        simpa [B] using div_mul_cancel₀ ε hmax
  refine ⟨δ, hδPos, x, ?_, ?_, ?_, huNorm hδNorm⟩
  · -- The finite-length branch uses the exact range pseudoinverse,
    -- so the approximation error is zero.
    simpa [x, pinv] using hε.le
  · -- Applying the same reconstruction map to equal data yields no transport error.
    simp [hmap, hε.le]
  · -- The exact-data reconstruction error is controlled by the full finite-support bias bound.
    calc
      ‖S.reconstructionFamily w h_bound (αChoice δ) (K (x : H₁)) - (x : H₁)‖
          = ‖S.reconstructionFamily w h_bound (αChoice δ) (g : H₂) - pinv‖ := by
              simp [x, pinv, hmap]
      _ ≤ B * ‖pinv‖ := hheadRaw
      _ ≤ ε := hBmul

/-- For a fixed canonical initial segment, the exact-data
reconstructions along `αChoice δ` converge to that same initial segment as `δ → 0⁺`. -/
theorem tendsto_reconstruction_truncatedRangeInverse
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (g : K.range) (h_length : S.length = ⊤) (N : ℕ) :
    Tendsto
      (fun δ ↦
        S.reconstructionFamily w h_bound (αChoice δ)
          (K (S.truncatedRangeInverse g h_length N : H₁)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (S.truncatedRangeInverse g h_length N : H₁)) := by
  let xN : K.kerᗮ := S.truncatedRangeInverse g h_length N
  let F : Finset S.Index := (Finset.range N).image (S.natIndex h_length)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B : ℝ := ε / (2 * max ‖(xN : H₁)‖ 1)
  have hBpos : 0 < B := by
    -- Normalize the bias budget by `max ‖xN‖ 1` so the head error stays below `ε`.
    have hden : 0 < 2 * max ‖(xN : H₁)‖ 1 := by
      positivity
    exact div_pos hε hden
  obtain ⟨u, hu, huBias⟩ :=
    exists_initialSegmentBias_radius S w lα αChoice h_choice h_pointwise h_length N hBpos
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hu) ?_
  intro δ hδ
  have hsupport :
      ∀ j ∉ F, S.rightBasis.repr xN j = 0 := by
    -- The canonical initial segment is supported on the first `N` `natIndex` modes only.
    simpa [F, xN] using S.truncatedRangeInverse_support g h_length N
  have hBsupport :
      ∀ j ∈ F, |w (αChoice δ) (S.singularValue j ^ 2) - 1| ≤ B := by
    intro j hj
    rcases Finset.mem_image.1 hj with ⟨i, hi, rfl⟩
    -- Repackage the initial-segment bias radius as a supportwise estimate on `F`.
    exact huBias hδ i (Finset.mem_range.1 hi)
  have hhead :
      ‖S.reconstructionFamily w h_bound (αChoice δ) (K (xN : H₁)) - (xN : H₁)‖ ≤
        B * ‖(xN : H₁)‖ := by
    -- On exact data `K xN`, only the supported bias multipliers contribute to the error.
    simpa [F, xN] using
      norm_finiteSupportError_le
        S w h_bound (αChoice δ) F xN hsupport B hBpos.le hBsupport
  have hmax : 0 < max ‖(xN : H₁)‖ 1 := by
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBmul :
      B * ‖(xN : H₁)‖ < ε := by
    -- The `max ‖xN‖ 1` normalization turns the supported head estimate into an `ε`-bound.
    calc
      B * ‖(xN : H₁)‖ ≤ B * max ‖(xN : H₁)‖ 1 := by
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hBpos.le
      _ = ε / 2 := by
        have hmax_ne : max ‖(xN : H₁)‖ 1 ≠ 0 := ne_of_gt hmax
        dsimp [B]
        field_simp [hmax_ne]
      _ < ε := by
        linarith
  -- The supported head estimate is eventually smaller than the target ball radius.
  simpa [dist_eq_norm] using lt_of_le_of_lt hhead hBmul

/-- For a fixed canonical initial segment, one can choose a positive
parameter stage where both the exact-data head error and the norm-product term are below any
prescribed tolerance. -/
private theorem existsInitialSegmentExactDataStage
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (h_length : S.length = ⊤) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,
      ‖S.reconstructionFamily w h_bound (αChoice δ)
            (K (S.truncatedRangeInverse g h_length N : H₁)) -
          (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ ε ∧
      ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ ≤ ε := by
  have hconv :=
    tendsto_reconstruction_truncatedRangeInverse
      S w h_bound lα αChoice h_choice h_pointwise g h_length N
  have hHeadEvent :
      {δ : ℝ |
          ‖S.reconstructionFamily w h_bound (αChoice δ)
                (K (S.truncatedRangeInverse g h_length N : H₁)) -
              (S.truncatedRangeInverse g h_length N : H₁)‖ < ε} ∈
        nhdsWithin 0 (Set.Ioi 0) := by
    -- Turn convergence of the fixed head into a concrete right-neighborhood head-error set.
    refine Filter.mem_of_superset (Metric.tendsto_nhds.1 hconv ε hε) ?_
    intro δ hδ
    simpa [dist_eq_norm] using hδ
  obtain ⟨uHead, huHeadPos, huHead⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp hHeadEvent
  change 0 < uHead at huHeadPos
  obtain ⟨uNorm, huNormPos, huNorm⟩ :=
    normProductRadius S w h_bound αChoice h_norm hε
  let δ : ℝ := min (uHead / 2) (uNorm / 2)
  have hδPos : 0 < δ := by
    -- Halving both admissible radii keeps the selected stage positive.
    dsimp [δ]
    refine lt_min ?_ ?_
    · linarith
    · linarith
  have hδHead : δ ∈ Set.Ioo 0 uHead := by
    -- The selected stage lies inside the head-error neighborhood.
    constructor
    · exact hδPos
    · calc
        δ ≤ uHead / 2 := by
          dsimp [δ]
          exact min_le_left _ _
        _ < uHead := by
          linarith
  have hδNorm : δ ∈ Set.Ioo 0 uNorm := by
    -- The same stage also lies inside the norm-product neighborhood.
    constructor
    · exact hδPos
    · calc
        δ ≤ uNorm / 2 := by
          dsimp [δ]
          exact min_le_right _ _
        _ < uNorm := by
          linarith
  refine ⟨δ, hδPos, ?_, huNorm hδNorm⟩
  -- Combine the head-error neighborhood with the norm-product neighborhood at the same stage.
  exact (huHead hδHead).le

/-- For a fixed canonical initial segment, the exact-data head error and
the norm-product bound hold uniformly on a whole right-neighborhood interval `(0, u)`. -/
private theorem existsInitialSegmentExactDataWindow
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (h_length : S.length = ⊤) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u > 0, ∀ ⦃δ : ℝ⦄, δ ∈ Set.Ioo 0 u →
      ‖S.reconstructionFamily w h_bound (αChoice δ)
            (K (S.truncatedRangeInverse g h_length N : H₁)) -
          (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ ε ∧
      ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ ≤ ε := by
  have hconv :=
    tendsto_reconstruction_truncatedRangeInverse
      S w h_bound lα αChoice h_choice h_pointwise g h_length N
  have hHeadEvent :
      {δ : ℝ |
          ‖S.reconstructionFamily w h_bound (αChoice δ)
                (K (S.truncatedRangeInverse g h_length N : H₁)) -
              (S.truncatedRangeInverse g h_length N : H₁)‖ < ε} ∈
        nhdsWithin 0 (Set.Ioi 0) := by
    -- Recast exact-data convergence of the fixed head as an interval-valued neighborhood.
    refine Filter.mem_of_superset (Metric.tendsto_nhds.1 hconv ε hε) ?_
    intro δ hδ
    simpa [dist_eq_norm] using hδ
  obtain ⟨uHead, huHeadPos, huHead⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp hHeadEvent
  obtain ⟨uNorm, huNormPos, huNorm⟩ :=
    normProductRadius S w h_bound αChoice h_norm hε
  refine ⟨min uHead uNorm, lt_min huHeadPos huNormPos, ?_⟩
  intro δ hδ
  have hδHead : δ ∈ Set.Ioo 0 uHead := by
    refine ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
  have hδNorm : δ ∈ Set.Ioo 0 uNorm := by
    refine ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
  -- Both interval constraints now hold at the same parameter `δ`.
  exact ⟨(huHead hδHead).le, huNorm hδNorm⟩

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The buffered radii
`‖gSeq n - (g : H₂)‖ + (1 / 4 : ℝ) ^ n` stay in `Set.Ioi 0` and converge to `0`. -/
private theorem bufferedDatumError_tendstoWithin
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂))) :
    let δSeq : ℕ → ℝ := fun n ↦ ‖gSeq n - (g : H₂)‖ + (1 / 4 : ℝ) ^ n
    Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  let δSeq : ℕ → ℝ := fun n ↦ ‖gSeq n - (g : H₂)‖ + (1 / 4 : ℝ) ^ n
  have hErr :
      Tendsto (fun n ↦ ‖gSeq n - (g : H₂)‖) atTop (𝓝 0) := by
    -- The datum error tends to `0` because `gSeq` converges to the exact datum `g`.
    have hgConst : Tendsto (fun _ : ℕ ↦ (g : H₂)) atTop (𝓝 (g : H₂)) := tendsto_const_nhds
    have hSub : Tendsto (fun n ↦ gSeq n - (g : H₂)) atTop (𝓝 (0 : H₂)) := by
      simpa using hgSeq.sub hgConst
    simpa using Tendsto.norm hSub
  have hPow :
      Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    -- The geometric buffer keeps the radii strictly positive while still vanishing.
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδ :
      Tendsto δSeq atTop (𝓝 0) := by
    -- The buffered radii are the sum of the datum error and a vanishing positive buffer.
    simpa [δSeq] using hErr.add hPow
  have hδpos : ∀ᶠ n : ℕ in atTop, δSeq n ∈ Set.Ioi 0 := by
    -- Every buffered radius is positive because the geometric buffer is positive.
    exact Filter.Eventually.of_forall fun n ↦ by
      change 0 < δSeq n
      have hpowPos : 0 < (1 / 4 : ℝ) ^ n := by
        positivity
      simpa [δSeq] using
        add_pos_of_nonneg_of_pos (norm_nonneg (gSeq n - (g : H₂))) hpowPos
  simpa [δSeq] using
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δSeq hδ hδpos

/-- Choosing the parameter from the buffered datum-error sequence makes
the purely noisy perturbation term converge to `0`. -/
private theorem bufferedChoiceNoiseBound_tendstoZero
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αChoice : ℝ → ι)
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂))) :
    let δSeq : ℕ → ℝ := fun n ↦ ‖gSeq n - (g : H₂)‖ + (1 / 4 : ℝ) ^ n
    Tendsto
      (fun n ↦
        ‖S.reconstructionFamily w h_bound (αChoice (δSeq n)) (gSeq n) -
            S.reconstructionFamily w h_bound (αChoice (δSeq n)) (g : H₂)‖)
      atTop (𝓝 0) := by
  let δSeq : ℕ → ℝ := fun n ↦ ‖gSeq n - (g : H₂)‖ + (1 / 4 : ℝ) ^ n
  have hδ :
      Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    -- Reuse the buffered-radius package so the norm-product hypothesis can be composed directly.
    simpa [δSeq] using
      bufferedDatumError_tendstoWithin g gSeq hgSeq
  have hprod :
      Tendsto
        (fun n ↦ ‖S.reconstructionFamily w h_bound (αChoice (δSeq n))‖ * δSeq n)
        atTop (𝓝 0) := by
    -- Compose the norm-product hypothesis with the buffered radii.
    change
      Tendsto
        ((fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ) ∘ δSeq)
        atTop (𝓝 0)
    exact h_norm.comp hδ
  have hbound :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δSeq n)) (gSeq n) -
            S.reconstructionFamily w h_bound (αChoice (δSeq n)) (g : H₂)‖ ≤
          ‖S.reconstructionFamily w h_bound (αChoice (δSeq n))‖ * δSeq n := by
    intro n
    -- The buffered radius dominates the true datum error, so the operator-norm estimate applies.
    calc
      ‖S.reconstructionFamily w h_bound (αChoice (δSeq n)) (gSeq n) -
          S.reconstructionFamily w h_bound (αChoice (δSeq n)) (g : H₂)‖
          ≤ ‖S.reconstructionFamily w h_bound (αChoice (δSeq n))‖ * ‖gSeq n - (g : H₂)‖ := by
            simpa only [dist_eq_norm] using
              (S.reconstructionFamily w h_bound (αChoice (δSeq n))).dist_le_opNorm (gSeq n) (g : H₂)
      _ ≤ ‖S.reconstructionFamily w h_bound (αChoice (δSeq n))‖ * δSeq n := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            dsimp [δSeq]
            exact le_add_of_nonneg_right (by positivity)
  simpa [δSeq] using
    squeeze_zero
      (fun n ↦ norm_nonneg _)
      hbound
      hprod

/-- When the singular system has finite length, the exact-data
reconstructions already converge along the raw buffered choice
`δBuf n = ‖gSeq n - g‖ + (1 / 4)^n`. -/
private theorem finiteLengthExactDataConvergesAlongBufferedChoice
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂)))
    (h_length : S.length ≠ ⊤) :
    let δBuf : ℕ → ℝ := fun n ↦ ‖gSeq n - (g : H₂)‖ + (1 / 4 : ℝ) ^ n
    Tendsto
      (fun n ↦
        S.reconstructionFamily w h_bound (αChoice (δBuf n)) (g : H₂))
      atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  classical
  have hFinite : (Set.univ : Set S.Index).Finite :=
    Set.finite_univ_iff.mpr (S.finiteIndexOfLengthNeTop h_length)
  let F : Finset S.Index := hFinite.toFinset
  have hF (j : S.Index) : j ∈ F := hFinite.mem_toFinset.mpr (Set.mem_univ j)
  let δBuf : ℕ → ℝ := fun n ↦ ‖gSeq n - (g : H₂)‖ + (1 / 4 : ℝ) ^ n
  let pinv : H₁ := (K.kerOrthogonalEquivRange.symm g : H₁)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := ε / (2 * max ‖pinv‖ 1)
  have hBpos : 0 < B := by
    -- The finite-length branch uses a fixed positive bias budget on the whole singular support.
    have hden : 0 < 2 * max ‖pinv‖ 1 := by
      positivity
    exact div_pos hε hden
  have hδ :
      Tendsto δBuf atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    -- The raw buffered radii still converge to `0` through positive parameters.
    simpa [δBuf] using
      bufferedDatumError_tendstoWithin g gSeq hgSeq
  have hBias :
      ∀ᶠ n in atTop,
        ∀ j : S.Index, |w (αChoice (δBuf n)) (S.singularValue j ^ 2) - 1| ≤ B := by
    -- Finite singular length lets us ask for the bias bound on all modes at once.
    filter_upwards [S.eventually_finiteSupportBias_le_along
      w lα αChoice h_choice h_pointwise F hBpos δBuf hδ] with n hn
    intro j
    exact hn j (hF j)
  have hBmul :
      B * ‖pinv‖ < ε := by
    -- The `max ‖pinv‖ 1` normalization turns the uniform bias bound into an `ε`-estimate.
    calc
      B * ‖pinv‖ ≤ B * max ‖pinv‖ 1 := by
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hBpos.le
      _ = ε / 2 := by
        have hmax : max ‖pinv‖ 1 ≠ 0 := by
          have hmaxPos : 0 < max ‖pinv‖ 1 := by
            exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          exact ne_of_gt hmaxPos
        dsimp [B]
        field_simp [hmax]
      _ < ε := by
        linarith
  rcases Filter.mem_atTop_sets.1 hBias with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hBiasAll :
      ∀ j : S.Index, |w (αChoice (δBuf n)) (S.singularValue j ^ 2) - 1| ≤ B := by
    intro j
    exact hN n hn j
  have hErr :
      ‖S.reconstructionFamily w h_bound (αChoice (δBuf n)) (g : H₂) - pinv‖ ≤
        B * ‖pinv‖ := by
    -- On exact data, the finite singular support reduces the error to the uniform bias budget.
    simpa [pinv] using
      norm_exactDataError_le
        S w h_bound g (αChoice (δBuf n)) B hBpos.le hBiasAll
  calc
    dist
        (S.reconstructionFamily w h_bound (αChoice (δBuf n)) (g : H₂))
        pinv =
        ‖S.reconstructionFamily w h_bound (αChoice (δBuf n)) (g : H₂) - pinv‖ := by
          rw [dist_eq_norm]
    _ ≤ B * ‖pinv‖ := hErr
    _ < ε := hBmul

omit [InnerProductSpace ℝ H₂] [CompleteSpace H₂] in
/-- Every positive error schedule can be matched by a strictly
increasing tail cutoff along a convergent datum sequence. -/
private theorem existsIncreasingTailCutoff
    {g : H₂} (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 g))
    (δStage : ℕ → ℝ)
    (hδStagePos : ∀ n, 0 < δStage n) :
    ∃ cut : ℕ → ℕ, StrictMono cut ∧
      ∀ n, ∀ k ≥ cut n, ‖gSeq k - g‖ ≤ δStage n := by
  classical
  have htail :
      ∀ n m : ℕ,
        ∃ N : ℕ, m < N ∧ ∀ k ≥ N, ‖gSeq k - g‖ ≤ δStage n := by
    intro n m
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hgSeq (δStage n) (hδStagePos n)
    refine ⟨max N (m + 1), ?_, ?_⟩
    · -- Stepping past `m` at each stage will make the recursive cutoff strictly increasing.
      exact lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right N (m + 1))
    · intro k hk
      have hkN : N ≤ k := le_trans (Nat.le_max_left N (m + 1)) hk
      -- Once `k` is beyond the chosen tail threshold, the datum error lies inside the stage ball.
      simpa [dist_eq_norm] using (hN k hkN).le
  let cut : ℕ → ℕ :=
    Nat.rec
      (Classical.choose (htail 0 0))
      (fun n prev ↦ Classical.choose (htail (n + 1) prev))
  have hcut_step : ∀ n, cut n < cut (n + 1) := by
    intro n
    induction n with
    | zero =>
        -- Unfold the first recursive step to read the strict tail advance from `htail`.
        simpa [cut] using (Classical.choose_spec (htail 1 (cut 0))).1
    | succ n ih =>
        -- Every later step uses the previous cutoff as the lower bound for the next tail.
        simpa [cut] using (Classical.choose_spec (htail (n + 2) (cut (n + 1)))).1
  have hcut_tail :
      ∀ n, ∀ k ≥ cut n, ‖gSeq k - g‖ ≤ δStage n := by
    intro n
    induction n with
    | zero =>
        -- The initial cutoff is chosen from the first tail witness for `δStage 0`.
        simpa [cut] using (Classical.choose_spec (htail 0 0)).2
    | succ n ih =>
        -- Each recursive cutoff carries the required tail estimate for the next stage radius.
        simpa [cut] using (Classical.choose_spec (htail (n + 1) (cut n))).2
  refine ⟨cut, strictMono_nat_of_lt_succ hcut_step, hcut_tail⟩

/-- Once one stage radius dominates both the exact-data defect and the
tail of the noisy datum sequence, the operator-norm estimate gives the whole noisy block bound. -/
private theorem noiseBlockBoundFromStageRadius
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (gSeq : ℕ → H₂) (α : ι) (δ : ℝ) (x : K.kerᗮ) (cut : ℕ) {ε : ℝ}
    (_hδPos : 0 < δ)
    (hdata : ‖(g : H₂) - K (x : H₁)‖ ≤ δ / 2)
    (hcut :
      ∀ k ≥ cut, ‖gSeq k - (g : H₂)‖ ≤ δ / 2)
    (hnorm :
      ‖S.reconstructionFamily w h_bound α‖ * δ ≤ ε) :
    ∀ k ≥ cut,
      ‖S.reconstructionFamily w h_bound α (gSeq k) -
          S.reconstructionFamily w h_bound α (K (x : H₁))‖ ≤
        ε := by
  intro k hk
  -- First collapse the datum mismatch to the single radius `δ` by a triangle inequality.
  have hdatum :
      ‖gSeq k - K (x : H₁)‖ ≤ δ := by
    have hdecomp :
        gSeq k - K (x : H₁) =
          (gSeq k - (g : H₂)) + ((g : H₂) - K (x : H₁)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      abel_nf
    rw [hdecomp]
    calc
      ‖(gSeq k - (g : H₂)) + ((g : H₂) - K (x : H₁))‖
          ≤ ‖gSeq k - (g : H₂)‖ + ‖(g : H₂) - K (x : H₁)‖ := norm_add_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add (hcut k hk) hdata
      _ = δ := by ring
  -- Then feed that datum bound into the operator-norm estimate at the chosen stage.
  calc
    ‖S.reconstructionFamily w h_bound α (gSeq k) -
        S.reconstructionFamily w h_bound α (K (x : H₁))‖
        ≤ ‖S.reconstructionFamily w h_bound α‖ * ‖gSeq k - K (x : H₁)‖ := by
          simpa only [dist_eq_norm] using
            (S.reconstructionFamily w h_bound α).dist_le_opNorm (gSeq k) (K (x : H₁))
    _ ≤ ‖S.reconstructionFamily w h_bound α‖ * δ := by
          exact mul_le_mul_of_nonneg_left hdatum (norm_nonneg _)
    _ ≤ ε := hnorm

/-- Exact-data control can be transferred from one `K.kerᗮ` head to
another at the same stage by paying only for their two datum defects and their ambient
distance. -/
private theorem exactDataHeadTransferFromDatum
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (α : ι) (xCore xStage : K.kerᗮ) :
    ‖S.reconstructionFamily w h_bound α (K (xStage : H₁)) - (xStage : H₁)‖ ≤
      ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
        ‖S.reconstructionFamily w h_bound α‖ *
          (‖(g : H₂) - K (xStage : H₁)‖ + ‖(g : H₂) - K (xCore : H₁)‖) +
        ‖(xStage : H₁) - (xCore : H₁)‖ := by
  let Rα := S.reconstructionFamily w h_bound α
  have hsplit :
      Rα (K (xStage : H₁)) - (xStage : H₁) =
        (Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))) +
          ((Rα (K (xCore : H₁)) - (xCore : H₁)) +
            ((xCore : H₁) - (xStage : H₁))) := by
    -- Split the later-head error into transport, core exact-data error, and head mismatch.
    simp [Rα, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hKdiff :
      ‖K (xStage : H₁) - K (xCore : H₁)‖ ≤
        ‖(g : H₂) - K (xStage : H₁)‖ + ‖(g : H₂) - K (xCore : H₁)‖ := by
    have hdecomp :
        K (xStage : H₁) - K (xCore : H₁) =
          (K (xStage : H₁) - (g : H₂)) + ((g : H₂) - K (xCore : H₁)) := by
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    rw [hdecomp]
    calc
      ‖(K (xStage : H₁) - (g : H₂)) + ((g : H₂) - K (xCore : H₁))‖
          ≤ ‖K (xStage : H₁) - (g : H₂)‖ + ‖(g : H₂) - K (xCore : H₁)‖ := by
            exact norm_add_le _ _
      _ = ‖(g : H₂) - K (xStage : H₁)‖ + ‖(g : H₂) - K (xCore : H₁)‖ := by
            rw [norm_sub_rev]
  have htransport :
      ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖ ≤
        ‖Rα‖ *
          (‖(g : H₂) - K (xStage : H₁)‖ + ‖(g : H₂) - K (xCore : H₁)‖) := by
    calc
      ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖
          ≤ ‖Rα‖ * ‖K (xStage : H₁) - K (xCore : H₁)‖ := by
            simpa only [dist_eq_norm, Rα] using
              (S.reconstructionFamily w h_bound α).dist_le_opNorm (K (xStage : H₁)) (K (xCore : H₁))
      _ ≤ ‖Rα‖ *
          (‖(g : H₂) - K (xStage : H₁)‖ + ‖(g : H₂) - K (xCore : H₁)‖) := by
            exact mul_le_mul_of_nonneg_left hKdiff (norm_nonneg _)
  -- Combine the transport estimate with the core exact-data error and the ambient head mismatch.
  rw [hsplit]
  calc
    ‖(Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))) +
        ((Rα (K (xCore : H₁)) - (xCore : H₁)) + ((xCore : H₁) - (xStage : H₁)))‖
        ≤ ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖ +
            ‖(Rα (K (xCore : H₁)) - (xCore : H₁)) + ((xCore : H₁) - (xStage : H₁))‖ := by
          exact norm_add_le _ _
    _ ≤ ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖ +
          (‖Rα (K (xCore : H₁)) - (xCore : H₁)‖ + ‖(xCore : H₁) - (xStage : H₁)‖) := by
          gcongr
          exact norm_add_le _ _
    _ ≤ ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
          ‖S.reconstructionFamily w h_bound α‖ *
            (‖(g : H₂) - K (xStage : H₁)‖ + ‖(g : H₂) - K (xCore : H₁)‖) +
          ‖(xStage : H₁) - (xCore : H₁)‖ := by
          have hdist :
              ‖(xCore : H₁) - (xStage : H₁)‖ = ‖(xStage : H₁) - (xCore : H₁)‖ := by
            rw [norm_sub_rev]
          calc
            ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖ +
                (‖Rα (K (xCore : H₁)) - (xCore : H₁)‖ +
                  ‖(xCore : H₁) - (xStage : H₁)‖)
                ≤ ‖Rα‖ *
                    (‖(g : H₂) - K (xStage : H₁)‖ + ‖(g : H₂) - K (xCore : H₁)‖) +
                    (‖Rα (K (xCore : H₁)) - (xCore : H₁)‖ +
                      ‖(xCore : H₁) - (xStage : H₁)‖) := by
                  exact add_le_add_left htransport _
            _ = ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
                  ‖S.reconstructionFamily w h_bound α‖ *
                    (‖(g : H₂) - K (xStage : H₁)‖ + ‖(g : H₂) - K (xCore : H₁)‖) +
                  ‖(xStage : H₁) - (xCore : H₁)‖ := by
                  rw [hdist]
                  ring

/-- Once the stage is fixed, moving from one exact-data head to another
only costs the transported datum difference and the ambient head displacement. -/
private theorem exactDataHeadTransferFromDistance
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (α : ι) (xCore xStage : K.kerᗮ) :
    ‖S.reconstructionFamily w h_bound α (K (xStage : H₁)) - (xStage : H₁)‖ ≤
      ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
        ‖S.reconstructionFamily w h_bound α‖ * ‖K ((xStage : H₁) - (xCore : H₁))‖ +
        ‖(xStage : H₁) - (xCore : H₁)‖ := by
  let Rα := S.reconstructionFamily w h_bound α
  have hsplit :
      Rα (K (xStage : H₁)) - (xStage : H₁) =
        (Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))) +
          ((Rα (K (xCore : H₁)) - (xCore : H₁)) +
            ((xCore : H₁) - (xStage : H₁))) := by
    -- Split the later-head exact-data error into transport, the core head error, and the
    -- ambient displacement between the two heads.
    simp [Rα, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have htransport :
      ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖ ≤
        ‖Rα‖ * ‖K ((xStage : H₁) - (xCore : H₁))‖ := by
    calc
      ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖
          ≤ ‖Rα‖ * ‖K (xStage : H₁) - K (xCore : H₁)‖ := by
            simpa only [dist_eq_norm, Rα] using
              (S.reconstructionFamily w h_bound α).dist_le_opNorm (K (xStage : H₁)) (K (xCore : H₁))
      _ = ‖Rα‖ * ‖K ((xStage : H₁) - (xCore : H₁))‖ := by
            rw [ContinuousLinearMap.map_sub]
  -- Combine the fixed-stage transport estimate with the core exact-data error.
  rw [hsplit]
  calc
    ‖(Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))) +
        ((Rα (K (xCore : H₁)) - (xCore : H₁)) + ((xCore : H₁) - (xStage : H₁)))‖
        ≤ ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖ +
            ‖(Rα (K (xCore : H₁)) - (xCore : H₁)) + ((xCore : H₁) - (xStage : H₁))‖ := by
          exact norm_add_le _ _
    _ ≤ ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖ +
          (‖Rα (K (xCore : H₁)) - (xCore : H₁)‖ + ‖(xCore : H₁) - (xStage : H₁)‖) := by
          gcongr
          exact norm_add_le _ _
    _ ≤ ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
          ‖S.reconstructionFamily w h_bound α‖ * ‖K ((xStage : H₁) - (xCore : H₁))‖ +
          ‖(xStage : H₁) - (xCore : H₁)‖ := by
          have hdist :
              ‖(xCore : H₁) - (xStage : H₁)‖ = ‖(xStage : H₁) - (xCore : H₁)‖ := by
            rw [norm_sub_rev]
          calc
            ‖Rα (K (xStage : H₁)) - Rα (K (xCore : H₁))‖ +
                (‖Rα (K (xCore : H₁)) - (xCore : H₁)‖ +
                  ‖(xCore : H₁) - (xStage : H₁)‖)
                ≤ ‖Rα‖ * ‖K ((xStage : H₁) - (xCore : H₁))‖ +
                    (‖Rα (K (xCore : H₁)) - (xCore : H₁)‖ +
                      ‖(xCore : H₁) - (xStage : H₁)‖) := by
                  exact add_le_add_left htransport _
            _ = ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
                  ‖S.reconstructionFamily w h_bound α‖ * ‖K ((xStage : H₁) - (xCore : H₁))‖ +
                  ‖(xStage : H₁) - (xCore : H₁)‖ := by
                  rw [hdist]
                  ring

/-- After rewriting the transported datum term through the operator
norm of `K`, the fixed-stage exact-data transfer estimate depends only on the ambient distance
between the two heads. -/
private theorem stageTransportDistanceBound
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (α : ι) (xCore xStage : K.kerᗮ) :
    ‖S.reconstructionFamily w h_bound α (K (xStage : H₁)) - (xStage : H₁)‖ ≤
      ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
        (‖S.reconstructionFamily w h_bound α‖ * ‖K‖ + 1) *
          ‖(xStage : H₁) - (xCore : H₁)‖ := by
  let Rα := S.reconstructionFamily w h_bound α
  have hK :
      ‖K ((xStage : H₁) - (xCore : H₁))‖ ≤
        ‖K‖ * ‖(xStage : H₁) - (xCore : H₁)‖ := by
    -- Bound the transported head displacement by the operator norm of `K`.
    exact K.le_opNorm ((xStage : H₁) - (xCore : H₁))
  -- Replace the `K`-transport term in the exact-data transfer estimate by the ambient distance.
  calc
    ‖Rα (K (xStage : H₁)) - (xStage : H₁)‖
        ≤ ‖Rα (K (xCore : H₁)) - (xCore : H₁)‖ +
            ‖Rα‖ * ‖K ((xStage : H₁) - (xCore : H₁))‖ +
            ‖(xStage : H₁) - (xCore : H₁)‖ := by
          simpa [Rα] using
            exactDataHeadTransferFromDistance
              S w h_bound α xCore xStage
    _ ≤ ‖Rα (K (xCore : H₁)) - (xCore : H₁)‖ +
          ‖Rα‖ * (‖K‖ * ‖(xStage : H₁) - (xCore : H₁)‖) +
            ‖(xStage : H₁) - (xCore : H₁)‖ := by
          gcongr
    _ = ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
          (‖S.reconstructionFamily w h_bound α‖ * ‖K‖ + 1) *
            ‖(xStage : H₁) - (xCore : H₁)‖ := by
          ring

/-- Once a stage `α` and a radius `δCore` are fixed, a later canonical
initial segment can be chosen to satisfy both the datum cutoff `δCore / 2` and the normalized
approximation budget for that same fixed stage. -/
private theorem existsLaterInitialSegmentForFixedStage
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (h_length : S.length = ⊤)
    (α : ι) (n : ℕ) (δCore : ℝ) (hδCorePos : 0 < δCore) (NMin : ℕ) :
    ∃ N ≥ NMin,
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
          (S.truncatedRangeInverse g h_length N : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n /
          (8 * (‖S.reconstructionFamily w h_bound α‖ * ‖K‖ + 1)) ∧
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
          (S.truncatedRangeInverse g h_length N : H₁)‖ ≤
        δCore / 2 ∧
      ‖(g : H₂) - K (S.truncatedRangeInverse g h_length N : H₁)‖ ≤
        δCore / 2 := by
  let ηApprox : ℝ :=
    min
      ((1 / 4 : ℝ) ^ n /
        (8 * (‖S.reconstructionFamily w h_bound α‖ * ‖K‖ + 1)))
      (δCore / 2)
  have hηApproxPos : 0 < ηApprox := by
    -- Both the normalized approximation budget and the datum cutoff are positive.
    dsimp [ηApprox]
    refine lt_min ?_ ?_
    · positivity
    · linarith
  obtain ⟨N0, hN0⟩ :=
    eventually_truncatedRangeInverse_approx
      S g h_length (η := ηApprox) hηApproxPos
  let N := max N0 NMin
  have hNNow := hN0 N (le_max_left _ _)
  refine ⟨N, le_max_right _ _, ?_, ?_, ?_⟩
  · -- The chosen later head satisfies the fixed-stage normalized approximation budget.
    exact le_trans hNNow.1 (min_le_left _ _)
  · -- The same approximation estimate also lies inside the datum cutoff radius.
    exact le_trans hNNow.1 (min_le_right _ _)
  · -- The exact datum of the later head is already inside the required `δCore / 2` ball.
    exact le_trans hNNow.2 (min_le_right _ _)

/-- For one geometric tolerance `(1 / 4)^n`, one can already choose a
single canonical exact-data stage that controls a core head and the norm product. -/
private theorem existsInfiniteLengthExactDataRadius
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (h_length : S.length = ⊤) (n : ℕ) :
    ∃ δStage > 0, ∃ NStage : ℕ,
      let xStage : K.kerᗮ := S.truncatedRangeInverse g h_length NStage
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xStage : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n / 8 ∧
        ‖S.reconstructionFamily w h_bound (αChoice δStage) (K (xStage : H₁)) -
            (xStage : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n / 4 ∧
        ‖S.reconstructionFamily w h_bound (αChoice δStage)‖ * δStage ≤
          (1 / 4 : ℝ) ^ n / 4 := by
  have happroxScale : 0 < (1 / 4 : ℝ) ^ n / 8 := by
    positivity
  obtain ⟨N0, hN0⟩ :=
    eventually_truncatedRangeInverse_approx
      S g h_length (η := (1 / 4 : ℝ) ^ n / 8) happroxScale
  have happrox0 :
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
          (S.truncatedRangeInverse g h_length N0 : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n / 8 := by
    -- Freeze one canonical core head with the target geometric approximation budget.
    exact (hN0 N0 le_rfl).1
  have hheadScale : 0 < (1 / 4 : ℝ) ^ n / 4 := by
    positivity
  obtain ⟨δStage, hδStagePos, hhead, hnormStage⟩ :=
    existsInitialSegmentExactDataStage
      S w h_bound lα αChoice h_choice h_pointwise h_norm g h_length N0 hheadScale
  refine ⟨δStage, hδStagePos, N0, ?_, ?_, ?_⟩
  · -- The chosen core stage inherits the canonical initial-segment approximation estimate.
    simpa using happrox0
  · -- The exact-data head control comes from the one-stage initial-segment theorem.
    simpa using hhead
  · -- The same stage also satisfies the required norm-product bound.
    simpa using hnormStage

/-- Any positive-null schedule admits a strict subsequence along which
the norm product already obeys the geometric budget required by the infinite branch. -/
private theorem existsNormControlledSubsequenceAlongChoice
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αChoice : ℝ → ι)
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (δSeq : ℕ → ℝ)
    (hδSeq : Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0))) :
    ∃ stageOf : ℕ → ℕ, StrictMono stageOf ∧
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δSeq (stageOf n)))‖ *
            δSeq (stageOf n) ≤
          (1 / 4 : ℝ) ^ n / 4 := by
  let prodSeq : ℕ → ℝ := fun n ↦
    ‖S.reconstructionFamily w h_bound (αChoice (δSeq n))‖ * δSeq n
  have hprod : Tendsto prodSeq atTop (𝓝 0) := by
    -- Compose the neighborhood norm-product hypothesis with the concrete positive-null schedule.
    change
      Tendsto
        ((fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ) ∘ δSeq)
        atTop (𝓝 0)
    simpa [Function.comp, prodSeq] using h_norm.comp hδSeq
  have htail :
      ∀ n m : ℕ, ∃ N : ℕ, m < N ∧
        ∀ k ≥ N, prodSeq k ≤ (1 / 4 : ℝ) ^ n / 4 := by
    intro n m
    have hε : 0 < (1 / 4 : ℝ) ^ n / 4 := by
      positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hprod ((1 / 4 : ℝ) ^ n / 4) hε
    refine ⟨max N (m + 1), ?_, ?_⟩
    · -- Stepping past `m` at each stage makes the chosen selector strictly increasing.
      exact lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right N (m + 1))
    · intro k hk
      have hkN : N ≤ k := le_trans (Nat.le_max_left N (m + 1)) hk
      have habs : |prodSeq k| < (1 / 4 : ℝ) ^ n / 4 := by
        -- The tail of the composed norm product already lies in the target `ε`-ball.
        simpa [prodSeq, Real.dist_eq] using hN k hkN
      exact le_trans (le_abs_self _) habs.le
  let stageOf : ℕ → ℕ :=
    Nat.rec
      (Classical.choose (htail 0 0))
      (fun n prev ↦ Classical.choose (htail (n + 1) prev))
  have hstageStep : ∀ n, stageOf n < stageOf (n + 1) := by
    intro n
    induction n with
    | zero =>
        -- The first recursive step starts strictly after the base stage.
        simpa [stageOf] using (Classical.choose_spec (htail 1 (stageOf 0))).1
    | succ n ih =>
        -- Every later recursive step starts strictly after the previous chosen stage.
        simpa [stageOf] using (Classical.choose_spec (htail (n + 2) (stageOf (n + 1)))).1
  have hstageNorm :
      ∀ n, prodSeq (stageOf n) ≤ (1 / 4 : ℝ) ^ n / 4 := by
    intro n
    induction n with
    | zero =>
        -- The base stage already satisfies the zeroth geometric norm-product budget.
        exact (Classical.choose_spec (htail 0 0)).2 _ le_rfl
    | succ n ih =>
        -- Each recursive stage inherits the corresponding geometric norm-product estimate.
        exact (Classical.choose_spec (htail (n + 1) (stageOf n))).2 _ le_rfl
  refine ⟨stageOf, strictMono_nat_of_lt_succ hstageStep, ?_⟩
  intro n
  -- Unfold the packaged sequence notation and read off the stored stage estimate.
  simpa [prodSeq] using hstageNorm n

/-- Every positive-null schedule still hits any prescribed right
neighborhood of `0` after any finite cutoff. -/
private theorem existsLaterScheduleIndexInWindow
    (δSeq : ℕ → ℝ)
    (hδSeq : Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0)))
    (m : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ k > m, δSeq k ∈ Set.Ioo 0 u := by
  have hwindow : ∀ᶠ k : ℕ in atTop, δSeq k ∈ Set.Ioo 0 u := by
    -- Compose the positive-null schedule with the standard right-neighborhood interval at `0`.
    exact hδSeq.eventually (Ioo_mem_nhdsGT hu)
  rcases Filter.mem_atTop_sets.1 hwindow with ⟨N, hN⟩
  refine ⟨max N (m + 1), ?_, ?_⟩
  · -- Choosing the maximum with `m + 1` forces the later schedule index to lie past `m`.
    exact lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right N (m + 1))
  · -- The chosen stage is still inside the prescribed right-neighborhood interval.
    exact hN _ (Nat.le_max_left N (m + 1))

/-- After any cutoff, one can still find a later schedule stage whose
norm product satisfies the geometric budget required for the infinite exact-data branch. -/
private theorem existsLaterNormControlledStage
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αChoice : ℝ → ι)
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (δSeq : ℕ → ℝ)
    (hδSeq : Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0)))
    (m n : ℕ) :
    ∃ k > m,
      ‖S.reconstructionFamily w h_bound (αChoice (δSeq k))‖ * δSeq k ≤
        (1 / 4 : ℝ) ^ n / 4 := by
  have hε : 0 < (1 / 4 : ℝ) ^ n / 4 := by
    positivity
  obtain ⟨u, huPos, huNorm⟩ :=
    normProductRadius S w h_bound αChoice h_norm hε
  obtain ⟨k, hk, hkWindow⟩ :=
    existsLaterScheduleIndexInWindow δSeq hδSeq m huPos
  refine ⟨k, hk, ?_⟩
  -- The stage chosen inside the norm-product window inherits the required geometric bound.
  exact huNorm hkWindow

/-- After any cutoff, a fixed canonical initial segment still appears at
a later schedule stage where both its exact-data head error and the norm product lie below the
same prescribed tolerance. -/
private theorem existsLaterScheduleStageForInitialSegmentWindow
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (h_length : S.length = ⊤)
    (δSeq : ℕ → ℝ)
    (hδSeq : Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0)))
    (N m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k > m,
      0 < δSeq k ∧
      ‖S.reconstructionFamily w h_bound (αChoice (δSeq k))
            (K (S.truncatedRangeInverse g h_length N : H₁)) -
          (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ ε ∧
      ‖S.reconstructionFamily w h_bound (αChoice (δSeq k))‖ * δSeq k ≤ ε := by
  obtain ⟨u, huPos, huWindow⟩ :=
    existsInitialSegmentExactDataWindow
      S w h_bound lα αChoice h_choice h_pointwise h_norm g h_length N hε
  obtain ⟨k, hk, hkWindow⟩ :=
    existsLaterScheduleIndexInWindow δSeq hδSeq m huPos
  refine ⟨k, hk, hkWindow.1, ?_, ?_⟩
  · -- Evaluate the fixed-head neighborhood bounds at the chosen later schedule index.
    exact (huWindow hkWindow).1
  · -- The same schedule index inherits the norm-product bound from the common window.
    exact (huWindow hkWindow).2

/-- Once a filter stage `α` is fixed, continuity of the corresponding
reconstruction operator turns `gSeq → g` into a uniform tail cutoff for that stage. -/
private theorem existsFixedOperatorTailCutoff
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂)))
    (α : ι) (m n : ℕ) :
    ∃ cut > m,
      ∀ k ≥ cut,
        ‖S.reconstructionFamily w h_bound α (gSeq k) -
            S.reconstructionFamily w h_bound α (g : H₂)‖ ≤
          (1 / 4 : ℝ) ^ n / 2 := by
  let Rα := S.reconstructionFamily w h_bound α
  have hε : 0 < (1 / 4 : ℝ) ^ n / 2 := by
    positivity
  have hcomp :
      Tendsto ((fun x : H₂ ↦ Rα x) ∘ gSeq) atTop (𝓝 (Rα (g : H₂))) := by
    exact Rα.continuous.continuousAt.tendsto.comp hgSeq
  obtain ⟨cut0, hcut0⟩ := Metric.tendsto_atTop.1 hcomp ((1 / 4 : ℝ) ^ n / 2) hε
  refine ⟨max cut0 (m + 1), ?_, ?_⟩
  · -- Taking the maximum with `m + 1` preserves the continuity cutoff while forcing `cut > m`.
    exact lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_max_right cut0 (m + 1))
  · intro k hk
    have hk0 : cut0 ≤ k := le_trans (Nat.le_max_left cut0 (m + 1)) hk
    -- Beyond the chosen cutoff, every noisy datum lies inside the fixed operator ball.
    simpa [dist_eq_norm, Rα] using (hcut0 k hk0).le

/-- A fixed reconstruction operator admits an explicit datum radius on
which the transport to the exact datum is bounded by any prescribed tolerance. -/
private theorem fixedOperatorDatumRadius
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (α : ι) (g : K.range) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y : H₂, ‖y - (g : H₂)‖ ≤ ρ →
      ‖S.reconstructionFamily w h_bound α y -
          S.reconstructionFamily w h_bound α (g : H₂)‖ ≤ ε := by
  let Rα := S.reconstructionFamily w h_bound α
  let ρ : ℝ := ε / (‖Rα‖ + 1)
  have hρPos : 0 < ρ := by
    -- The explicit operator-norm radius is positive because `ε > 0` and `‖Rα‖ + 1 > 0`.
    dsimp [ρ]
    positivity
  refine ⟨ρ, hρPos, ?_⟩
  intro y hy
  have hratio : ‖Rα‖ / (‖Rα‖ + 1) ≤ (1 : ℝ) := by
    have hdenPos : 0 < ‖Rα‖ + 1 := by
      positivity
    have hdenNe : ‖Rα‖ + 1 ≠ 0 := ne_of_gt hdenPos
    have hrecipNonneg : 0 ≤ 1 / (‖Rα‖ + 1) := by
      positivity
    -- Rewrite the ratio as `1 - 1 / (‖Rα‖ + 1)` to compare directly with `1`.
    calc
      ‖Rα‖ / (‖Rα‖ + 1) = 1 - 1 / (‖Rα‖ + 1) := by
        field_simp [hdenNe]
        ring
      _ ≤ 1 := by
        linarith
  calc
    ‖S.reconstructionFamily w h_bound α y -
        S.reconstructionFamily w h_bound α (g : H₂)‖
        ≤ ‖Rα‖ * ‖y - (g : H₂)‖ := by
          simpa only [dist_eq_norm, Rα] using
            (S.reconstructionFamily w h_bound α).dist_le_opNorm y (g : H₂)
    _ ≤ ‖Rα‖ * ρ := by
          exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = ε * (‖Rα‖ / (‖Rα‖ + 1)) := by
          dsimp [ρ]
          ring
    _ ≤ ε * 1 := by
          exact mul_le_mul_of_nonneg_left hratio hε.le
    _ = ε := by
          ring

/-- If a later head is within the fixed-stage transport scale of a core
head, then the core exact-data estimate transfers to the later head with the desired geometric
budget. -/
private theorem laterInitialSegmentHeadBoundFromDistance
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (α : ι) (xCore xStage : K.kerᗮ) (n : ℕ)
    (hcore :
      ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n / 4)
    (hdist :
      ‖(xStage : H₁) - (xCore : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n /
          (4 * (‖S.reconstructionFamily w h_bound α‖ * ‖K‖ + 1))) :
    ‖S.reconstructionFamily w h_bound α (K (xStage : H₁)) - (xStage : H₁)‖ ≤
      (1 / 4 : ℝ) ^ n / 2 := by
  let factor : ℝ := ‖S.reconstructionFamily w h_bound α‖ * ‖K‖ + 1
  have hfactorPos : 0 < factor := by
    -- The transport factor is strictly positive because it is a nonnegative term plus `1`.
    dsimp [factor]
    positivity
  have htransport :
      ‖S.reconstructionFamily w h_bound α (K (xStage : H₁)) - (xStage : H₁)‖ ≤
        ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
          factor * ‖(xStage : H₁) - (xCore : H₁)‖ := by
    -- Rewrite the generic fixed-stage transfer estimate with the local transport factor name.
    simpa [factor] using
      stageTransportDistanceBound
        S w h_bound α xCore xStage
  have hfactor_ne : factor ≠ 0 := ne_of_gt hfactorPos
  calc
    ‖S.reconstructionFamily w h_bound α (K (xStage : H₁)) - (xStage : H₁)‖
        ≤ ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
            factor * ‖(xStage : H₁) - (xCore : H₁)‖ := htransport
    _ ≤ (1 / 4 : ℝ) ^ n / 4 +
          factor * ((1 / 4 : ℝ) ^ n / (4 * factor)) := by
          exact add_le_add hcore (mul_le_mul_of_nonneg_left hdist hfactorPos.le)
    _ = (1 / 4 : ℝ) ^ n / 4 + (1 / 4 : ℝ) ^ n / 4 := by
          field_simp [factor, hfactor_ne]
    _ = (1 / 4 : ℝ) ^ n / 2 := by
          ring

/-- A fixed-stage head bound transfers to a later head as soon as the
ambient displacement is already controlled in the transport-budget scale. -/
private theorem laterInitialSegmentHeadBoundFromTransportBudget
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (α : ι) (xCore xStage : K.kerᗮ) (n : ℕ)
    (hcore :
      ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n / 4)
    (hbudget :
      (‖S.reconstructionFamily w h_bound α‖ * ‖K‖ + 1) *
          ‖(xStage : H₁) - (xCore : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n / 4) :
    ‖S.reconstructionFamily w h_bound α (K (xStage : H₁)) - (xStage : H₁)‖ ≤
      (1 / 4 : ℝ) ^ n / 2 := by
  -- Consume the packaged transport budget directly in the stable fixed-stage transfer estimate.
  calc
    ‖S.reconstructionFamily w h_bound α (K (xStage : H₁)) - (xStage : H₁)‖
        ≤ ‖S.reconstructionFamily w h_bound α (K (xCore : H₁)) - (xCore : H₁)‖ +
            (‖S.reconstructionFamily w h_bound α‖ * ‖K‖ + 1) *
              ‖(xStage : H₁) - (xCore : H₁)‖ := by
          exact stageTransportDistanceBound S w h_bound α xCore xStage
    _ ≤ (1 / 4 : ℝ) ^ n / 4 + (1 / 4 : ℝ) ^ n / 4 := by
          exact add_le_add hcore hbudget
    _ = (1 / 4 : ℝ) ^ n / 2 := by
          ring

/-- The infinite branch only needs one exact-data block for each
geometric budget. A uniform bound `M` on the filter lets the transport term be paid for by the
canonical head approximation, instead of the operator norm of the reconstruction family. -/
private theorem existsInfiniteLengthExactDataBlock
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (h_length : S.length = ⊤) (n : ℕ) :
    ∃ αBlock : ι, ∃ xBlock : K.kerᗮ,
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xBlock : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n / 2 ∧
      ‖S.reconstructionFamily w h_bound αBlock (g : H₂) -
          S.reconstructionFamily w h_bound αBlock (K (xBlock : H₁))‖ ≤
        (1 / 4 : ℝ) ^ n / 4 ∧
      ‖S.reconstructionFamily w h_bound αBlock (K (xBlock : H₁)) - (xBlock : H₁)‖ ≤
        (1 / 4 : ℝ) ^ n / 2 := by
  have hε2 : 0 < (1 / 4 : ℝ) ^ n / 2 := by positivity
  have hη : 0 < min ((1 / 4 : ℝ) ^ n / 2) ((1 / 4 : ℝ) ^ n / (4 * (M + 1))) := by
    refine lt_min hε2 ?_
    positivity
  -- Choose the canonical head first; the transport budget only involves `M`, not the parameter.
  obtain ⟨N₀, hN₀⟩ :=
    eventually_truncatedRangeInverse_approx S g h_length
      (η := min ((1 / 4 : ℝ) ^ n / 2) ((1 / 4 : ℝ) ^ n / (4 * (M + 1)))) hη
  have hN := hN₀ N₀ le_rfl
  -- Then pick the filter parameter inside the exact-data window of that fixed head.
  obtain ⟨u, hu, hwin⟩ :=
    existsInitialSegmentExactDataWindow
      S w h_bound lα αChoice h_choice h_pointwise h_norm g h_length N₀
      (ε := (1 / 4 : ℝ) ^ n / 2) hε2
  let δ : ℝ := u / 2
  have hδ : δ ∈ Set.Ioo (0 : ℝ) u := by
    refine ⟨by positivity, ?_⟩
    have hpos : 0 < u := hu
    simp only [δ]
    linarith
  refine ⟨αChoice δ, S.truncatedRangeInverse g h_length N₀, ?_, ?_, ?_⟩
  · -- Ambient approximation budget.
    exact le_trans hN.1 (min_le_left _ _)
  · -- The transport term is controlled by the uniform filter bound times the approximation.
    calc
      ‖S.reconstructionFamily w h_bound (αChoice δ) (g : H₂) -
          S.reconstructionFamily w h_bound (αChoice δ)
            (K (S.truncatedRangeInverse g h_length N₀ : H₁))‖
          ≤ M * ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
              (S.truncatedRangeInverse g h_length N₀ : H₁)‖ :=
            norm_reconstructionFamily_sub_truncatedRangeInverse_le
              S w h_bound M hM0 hM g h_length (αChoice δ) N₀
      _ ≤ M * ((1 / 4 : ℝ) ^ n / (4 * (M + 1))) := by
            have hb : ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
                (S.truncatedRangeInverse g h_length N₀ : H₁)‖
                ≤ min ((1 / 4 : ℝ) ^ n / 2) ((1 / 4 : ℝ) ^ n / (4 * (M + 1))) := hN.1
            exact mul_le_mul_of_nonneg_left (le_trans hb (min_le_right _ _)) hM0
      _ ≤ (1 / 4 : ℝ) ^ n / 4 := by
            have hM1 : (0 : ℝ) < M + 1 := by linarith
            have hle : M / (M + 1) ≤ 1 := by
              rw [div_le_one hM1]
              linarith
            calc
              M * ((1 / 4 : ℝ) ^ n / (4 * (M + 1)))
                  = (M / (M + 1)) * ((1 / 4 : ℝ) ^ n / 4) := by
                    field_simp
              _ ≤ 1 * ((1 / 4 : ℝ) ^ n / 4) := by gcongr
              _ = (1 / 4 : ℝ) ^ n / 4 := by ring
  · -- The exact-data head bound comes from the window at the chosen head.
    exact (hwin hδ).1

/-- One infinite-branch block should choose a later cutoff, one filter
parameter, and one `K.kerᗮ` head so the approximation, exact-data head error, and noisy-to-head
transport term all fit the geometric stage budget. -/
private theorem existsInfiniteLengthChoiceBlock
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂)))
    (h_length : S.length = ⊤)
    (m n : ℕ) :
    ∃ cut : ℕ, ∃ αBlock : ι, ∃ xBlock : K.kerᗮ,
      m < cut ∧
        ‖(K.kerOrthogonalEquivRange.symm g : H₁) - ((xBlock : K.kerᗮ) : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n ∧
        ‖S.reconstructionFamily w h_bound αBlock (K ((xBlock : K.kerᗮ) : H₁)) -
            ((xBlock : K.kerᗮ) : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n ∧
        ∀ k ≥ cut,
          ‖S.reconstructionFamily w h_bound αBlock (gSeq k) -
              S.reconstructionFamily w h_bound αBlock (K ((xBlock : K.kerᗮ) : H₁))‖ ≤
            (1 / 4 : ℝ) ^ n := by
  obtain ⟨αBlock, xBlock, happrox, hexactTail, hhead⟩ :=
    existsInfiniteLengthExactDataBlock
      S w h_bound M hM0 hM lα αChoice h_choice h_pointwise h_norm g h_length n
  obtain ⟨cut, hcutGt, hcutTail⟩ :=
    existsFixedOperatorTailCutoff
      S w h_bound g gSeq hgSeq αBlock m n
  have hnoiseBlock :
      ∀ k ≥ cut,
        ‖S.reconstructionFamily w h_bound αBlock (gSeq k) -
            S.reconstructionFamily w h_bound αBlock (K (xBlock : H₁))‖ ≤
          (1 / 4 : ℝ) ^ n := by
    intro k hk
    have hsplit :
        S.reconstructionFamily w h_bound αBlock (gSeq k) -
            S.reconstructionFamily w h_bound αBlock (K (xBlock : H₁)) =
          (S.reconstructionFamily w h_bound αBlock (gSeq k) -
              S.reconstructionFamily w h_bound αBlock (g : H₂)) +
            (S.reconstructionFamily w h_bound αBlock (g : H₂) -
              S.reconstructionFamily w h_bound αBlock (K (xBlock : H₁))) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      abel_nf
    -- The noisy block splits into the fixed-operator noisy tail and the exact-data block error.
    rw [hsplit]
    calc
      ‖(S.reconstructionFamily w h_bound αBlock (gSeq k) -
            S.reconstructionFamily w h_bound αBlock (g : H₂)) +
          (S.reconstructionFamily w h_bound αBlock (g : H₂) -
            S.reconstructionFamily w h_bound αBlock (K (xBlock : H₁)))‖
          ≤ ‖S.reconstructionFamily w h_bound αBlock (gSeq k) -
                S.reconstructionFamily w h_bound αBlock (g : H₂)‖ +
              ‖S.reconstructionFamily w h_bound αBlock (g : H₂) -
                S.reconstructionFamily w h_bound αBlock (K (xBlock : H₁))‖ := by
            exact norm_add_le _ _
      _ ≤ (1 / 4 : ℝ) ^ n / 2 + (1 / 4 : ℝ) ^ n / 4 := by
            exact add_le_add (hcutTail k hk) hexactTail
      _ ≤ (1 / 4 : ℝ) ^ n := by
            have hpow_nonneg : 0 ≤ (1 / 4 : ℝ) ^ n := by
              positivity
            linarith
  refine ⟨cut, αBlock, xBlock, hcutGt, ?_, ?_, ?_⟩
  · -- The exact-data block already carries the required ambient approximation estimate.
    calc
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) - ((xBlock : K.kerᗮ) : H₁)‖
          ≤ (1 / 4 : ℝ) ^ n / 2 := by simpa using happrox
      _ ≤ (1 / 4 : ℝ) ^ n := by
          have hnonneg : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
          linarith
  · -- The direct exact-data block gives a stronger head estimate than the downstream block uses.
    calc
      ‖S.reconstructionFamily w h_bound αBlock (K ((xBlock : K.kerᗮ) : H₁)) -
          ((xBlock : K.kerᗮ) : H₁)‖
          ≤ (1 / 4 : ℝ) ^ n / 2 := by simpa using hhead
      _ ≤ (1 / 4 : ℝ) ^ n := by
          have hnonneg : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
          linarith
  · -- Combine the fixed-operator continuity cutoff with the exact-data block transport term.
    simpa using hnoiseBlock

/-- Recursively iterating one compatible infinite-branch block gives a
strictly increasing cutoff sequence together with blockwise parameters and heads. -/
private theorem existsInfiniteLengthChoiceBlocks
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂)))
    (h_length : S.length = ⊤) :
    ∃ cut : ℕ → ℕ, ∃ αBlock : ℕ → ι, ∃ xBlock : ℕ → K.kerᗮ,
      StrictMono cut ∧
        (∀ n,
          ‖(K.kerOrthogonalEquivRange.symm g : H₁) - ((xBlock n : K.kerᗮ) : H₁)‖ ≤
            (1 / 4 : ℝ) ^ n) ∧
        (∀ n,
          ‖S.reconstructionFamily w h_bound (αBlock n) (K ((xBlock n : K.kerᗮ) : H₁)) -
              ((xBlock n : K.kerᗮ) : H₁)‖ ≤
            (1 / 4 : ℝ) ^ n) ∧
        (∀ n, ∀ k ≥ cut n,
          ‖S.reconstructionFamily w h_bound (αBlock n) (gSeq k) -
              S.reconstructionFamily w h_bound (αBlock n) (K ((xBlock n : K.kerᗮ) : H₁))‖ ≤
            (1 / 4 : ℝ) ^ n) := by
  choose cutChoice αChoiceBlock xChoiceBlock hlt happrox hhead hnoise using
    fun m n ↦
      existsInfiniteLengthChoiceBlock
        S w h_bound M hM0 hM lα αChoice h_choice h_pointwise h_norm g gSeq hgSeq h_length m n
  let cut : ℕ → ℕ :=
    Nat.rec (cutChoice 0 0) fun n prev ↦ cutChoice prev (n + 1)
  let αBlock : ℕ → ι :=
    Nat.rec (αChoiceBlock 0 0) fun n _prev ↦ αChoiceBlock (cut n) (n + 1)
  let xBlock : ℕ → K.kerᗮ :=
    Nat.rec (xChoiceBlock 0 0) fun n _prev ↦ xChoiceBlock (cut n) (n + 1)
  let xBlockH : ℕ → H₁ := fun n ↦ (xBlock n).1
  have hcutMono : StrictMono cut := by
    -- Each recursive block is chosen strictly after the previous cutoff.
    refine strictMono_nat_of_lt_succ ?_
    intro n
    simpa [cut] using hlt (cut n) (n + 1)
  have happroxBlock :
      ∀ n,
        ‖(K.kerOrthogonalEquivRange.symm g : H₁) - xBlockH n‖ ≤
          (1 / 4 : ℝ) ^ n := by
    intro n
    cases n with
    | zero =>
        -- The zeroth block is the base witness chosen with lower cutoff `0`.
        simpa [xBlockH, xBlock] using happrox 0 0
    | succ n =>
        -- Every later block is chosen from the previous cutoff and the next stage budget.
        simpa [xBlockH, cut, xBlock] using happrox (cut n) (n + 1)
  have hheadBlock :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αBlock n) (K (xBlockH n)) - xBlockH n‖ ≤
          (1 / 4 : ℝ) ^ n := by
    intro n
    cases n with
    | zero =>
        -- The base block inherits its exact-data head bound from the zeroth block witness.
        simpa [xBlockH, αBlock, xBlock] using hhead 0 0
    | succ n =>
        -- The recursive block carries the stagewise exact-data bound chosen at stage `n + 1`.
        simpa [xBlockH, cut, αBlock, xBlock] using hhead (cut n) (n + 1)
  have hnoiseBlock :
      ∀ n, ∀ k ≥ cut n,
        ‖S.reconstructionFamily w h_bound (αBlock n) (gSeq k) -
            S.reconstructionFamily w h_bound (αBlock n) (K (xBlockH n))‖ ≤
          (1 / 4 : ℝ) ^ n := by
    intro n
    cases n with
    | zero =>
        -- The first block keeps its noisy tail bound from the initial witness.
        simpa [xBlockH, cut, αBlock, xBlock] using hnoise 0 0
    | succ n =>
        -- Later blocks inherit their noisy tail estimate from the recursive block witness.
        simpa [xBlockH, cut, αBlock, xBlock] using hnoise (cut n) (n + 1)
  refine ⟨cut, αBlock, xBlock, hcutMono, ?_, ?_, ?_⟩
  · intro n
    -- Fold the ambient-head notation back to the bundled `K.kerᗮ` sequence.
    simpa [xBlockH] using happroxBlock n
  · intro n
    -- Repackage the exact-data head bound through the ambient coercion of `xBlock n`.
    simpa [xBlockH] using hheadBlock n
  · intro n k hk
    -- Repackage the noisy tail bound through the same ambient-head notation.
    simpa [xBlockH] using hnoiseBlock n k hk

/-- A strictly increasing cutoff can be turned into a stage selector
that tends to infinity and is eventually admissible for the cutoff tail bounds. -/
private theorem existsStageIndexFromCutoff
    (cut : ℕ → ℕ) (hcutMono : StrictMono cut) :
    ∃ stageOf : ℕ → ℕ,
      Tendsto stageOf atTop atTop ∧
      ∀ᶠ k in atTop, cut (stageOf k) ≤ k := by
  let stageOf : ℕ → ℕ := fun k ↦ Nat.findGreatest (fun n ↦ cut n ≤ k) k
  have hcutLower : ∀ n, n ≤ cut n := by
    intro n
    induction n with
    | zero =>
        exact Nat.zero_le (cut 0)
    | succ n ihn =>
        -- A strictly increasing natural sequence advances by at least one at every step.
        exact le_trans (Nat.succ_le_succ ihn) (Nat.succ_le_of_lt (hcutMono (Nat.lt_succ_self n)))
  have hstageTendsto : Tendsto stageOf atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro n
    refine Filter.mem_atTop_sets.2 ?_
    refine ⟨cut n, fun k hk ↦ ?_⟩
    have hnk : n ≤ k := le_trans (hcutLower n) hk
    -- Once `k` passes `cut n`, the greatest reached cutoff index is at least `n`.
    exact Nat.le_findGreatest (P := fun m ↦ cut m ≤ k) hnk hk
  have hstageCut : ∀ᶠ k : ℕ in atTop, cut (stageOf k) ≤ k := by
    refine Filter.mem_atTop_sets.2 ?_
    refine ⟨cut 0, fun k hk ↦ ?_⟩
    -- Beyond the first cutoff, the chosen stage index really is an attained cutoff level.
    exact Nat.findGreatest_spec (P := fun n ↦ cut n ≤ k) (m := 0) (n := k) (Nat.zero_le _) hk
  exact ⟨stageOf, hstageTendsto, hstageCut⟩

/-- Once compatible infinite-branch blocks are available, the cutoff
construction turns them into the parameter sequence required by the `seq` clause. -/
private theorem infiniteLengthChoiceSequenceFromBlocks
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (gSeq : ℕ → H₂)
    (cut : ℕ → ℕ) (hcutMono : StrictMono cut)
    (αBlock : ℕ → ι) (xBlock : ℕ → K.kerᗮ)
    (happrox :
      ∀ n,
        ‖(K.kerOrthogonalEquivRange.symm g : H₁) - ((xBlock n : K.kerᗮ) : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n)
    (hhead :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αBlock n) (K ((xBlock n : K.kerᗮ) : H₁)) -
            ((xBlock n : K.kerᗮ) : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n)
    (hnoise :
      ∀ n, ∀ k ≥ cut n,
        ‖S.reconstructionFamily w h_bound (αBlock n) (gSeq k) -
            S.reconstructionFamily w h_bound (αBlock n) (K ((xBlock n : K.kerᗮ) : H₁))‖ ≤
          (1 / 4 : ℝ) ^ n) :
    ∃ αSeq : ℕ → ι,
      Tendsto
        (fun n ↦
          S.reconstructionFamily w h_bound (αSeq n) (gSeq n))
        atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  let stageOf : ℕ → ℕ := fun k ↦ Nat.findGreatest (fun n ↦ cut n ≤ k) k
  have hcutLower : ∀ n, n ≤ cut n := by
    intro n
    induction n with
    | zero =>
        exact Nat.zero_le (cut 0)
    | succ n ihn =>
        -- A strictly increasing natural cutoff sequence advances by at least one at each step.
        exact le_trans (Nat.succ_le_succ ihn) (Nat.succ_le_of_lt (hcutMono (Nat.lt_succ_self n)))
  have hstageTendsto : Tendsto stageOf atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro n
    refine Filter.mem_atTop_sets.2 ?_
    refine ⟨cut n, fun k hk ↦ ?_⟩
    have hnk : n ≤ k := le_trans (hcutLower n) hk
    -- Once `k` passes `cut n`, the greatest reached cutoff index is at least `n`.
    exact Nat.le_findGreatest (P := fun m ↦ cut m ≤ k) hnk hk
  have hstageCut : ∀ᶠ k : ℕ in atTop, cut (stageOf k) ≤ k := by
    refine Filter.mem_atTop_sets.2 ?_
    refine ⟨cut 0, fun k hk ↦ ?_⟩
    -- Beyond the first cutoff, `stageOf k` is a genuinely attained cutoff level.
    exact Nat.findGreatest_spec (P := fun n ↦ cut n ≤ k) (m := 0) (n := k) (Nat.zero_le _) hk
  let αSeq : ℕ → ι := fun k ↦ αBlock (stageOf k)
  refine ⟨αSeq, ?_⟩
  have hpow :
      Tendsto (fun k ↦ (1 / 4 : ℝ) ^ stageOf k) atTop (𝓝 0) := by
    -- The stage selector still tends to infinity, so the geometric block error vanishes.
    exact
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hstageTendsto
  have hthreePow :
      Tendsto (fun k ↦ (3 : ℝ) * (1 / 4 : ℝ) ^ stageOf k) atTop (𝓝 0) := by
    -- Summing the three blockwise geometric terms still gives a null sequence.
    simpa using tendsto_const_nhds.mul hpow
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Npow, hNpow⟩ := Metric.tendsto_atTop.1 hthreePow ε hε
  rcases Filter.mem_atTop_sets.1 hstageCut with ⟨Ncut, hNcut⟩
  refine ⟨max Npow Ncut, fun k hk ↦ ?_⟩
  have hkpow : Npow ≤ k := le_trans (le_max_left _ _) hk
  have hkcut : Ncut ≤ k := le_trans (le_max_right _ _) hk
  have hcutk : cut (stageOf k) ≤ k := hNcut k hkcut
  let Rk := S.reconstructionFamily w h_bound (αSeq k)
  have hsplit :
      ‖Rk (gSeq k) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
        ‖Rk (gSeq k) - Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁))‖ +
          ‖Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁)) -
              ((xBlock (stageOf k) : K.kerᗮ) : H₁)‖ +
            ‖((xBlock (stageOf k) : K.kerᗮ) : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
    -- Compare the noisy reconstruction with the block head chosen for `stageOf k`.
    have hdecomp :
        Rk (gSeq k) - (K.kerOrthogonalEquivRange.symm g : H₁) =
          (Rk (gSeq k) - Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁))) +
            ((Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁)) -
                ((xBlock (stageOf k) : K.kerᗮ) : H₁)) +
              (((xBlock (stageOf k) : K.kerᗮ) : H₁) -
                (K.kerOrthogonalEquivRange.symm g : H₁))) := by
      simp [Rk, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    rw [hdecomp]
    calc
      ‖(Rk (gSeq k) - Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁))) +
          ((Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁)) -
                ((xBlock (stageOf k) : K.kerᗮ) : H₁)) +
            (((xBlock (stageOf k) : K.kerᗮ) : H₁) -
              (K.kerOrthogonalEquivRange.symm g : H₁)))‖
          ≤ ‖Rk (gSeq k) - Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁))‖ +
              ‖(Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁)) -
                    ((xBlock (stageOf k) : K.kerᗮ) : H₁)) +
                  (((xBlock (stageOf k) : K.kerᗮ) : H₁) -
                    (K.kerOrthogonalEquivRange.symm g : H₁))‖ := by
            exact norm_add_le _ _
      _ ≤ ‖Rk (gSeq k) - Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁))‖ +
            (‖Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁)) -
                ((xBlock (stageOf k) : K.kerᗮ) : H₁)‖ +
              ‖((xBlock (stageOf k) : K.kerᗮ) : H₁) -
                  (K.kerOrthogonalEquivRange.symm g : H₁)‖) := by
            gcongr
            exact norm_add_le _ _
      _ = ‖Rk (gSeq k) - Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁))‖ +
            ‖Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁)) -
                ((xBlock (stageOf k) : K.kerᗮ) : H₁)‖ +
              ‖((xBlock (stageOf k) : K.kerᗮ) : H₁) -
                  (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
            ring
  have happrox' :
      ‖((xBlock (stageOf k) : K.kerᗮ) : H₁) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
        (1 / 4 : ℝ) ^ stageOf k := by
    simpa [norm_sub_rev] using happrox (stageOf k)
  have hsumBound :
      ‖Rk (gSeq k) - Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁))‖ +
          ‖Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁)) -
              ((xBlock (stageOf k) : K.kerᗮ) : H₁)‖ +
            ‖((xBlock (stageOf k) : K.kerᗮ) : H₁) -
                (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
        (1 / 4 : ℝ) ^ stageOf k +
          (1 / 4 : ℝ) ^ stageOf k +
            (1 / 4 : ℝ) ^ stageOf k := by
    -- Bound each of the three block terms by the shared geometric stage budget.
    exact
      add_le_add
        (add_le_add
          (by simpa [αSeq, Rk] using hnoise (stageOf k) k hcutk)
          (by simpa [αSeq, Rk] using hhead (stageOf k)))
        happrox'
  calc
    dist (Rk (gSeq k)) (K.kerOrthogonalEquivRange.symm g : H₁) =
        ‖Rk (gSeq k) - (K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
          rw [dist_eq_norm]
    _ ≤ ‖Rk (gSeq k) - Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁))‖ +
          ‖Rk (K ((xBlock (stageOf k) : K.kerᗮ) : H₁)) -
              ((xBlock (stageOf k) : K.kerᗮ) : H₁)‖ +
            ‖((xBlock (stageOf k) : K.kerᗮ) : H₁) -
                (K.kerOrthogonalEquivRange.symm g : H₁)‖ := hsplit
    _ ≤ (1 / 4 : ℝ) ^ stageOf k +
          (1 / 4 : ℝ) ^ stageOf k +
            (1 / 4 : ℝ) ^ stageOf k := hsumBound
    _ = (3 : ℝ) * (1 / 4 : ℝ) ^ stageOf k := by ring
    _ < ε := by
          have hN' := hNpow k hkpow
          simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg, mul_nonneg] using hN'

/-- The infinite singular-length branch should directly produce the
parameter sequence required by the `seq` clause, rather than an over-strong synchronized stage
package. -/
private theorem existsChoiceSequenceForSeqClause_infinite
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂)))
    (h_length : S.length = ⊤) :
    ∃ αSeq : ℕ → ι,
      Tendsto
        (fun n ↦
          S.reconstructionFamily w h_bound (αSeq n) (gSeq n))
        atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  obtain ⟨cut, αBlock, xBlock, hcutMono, happrox, hhead, hnoise⟩ :=
    existsInfiniteLengthChoiceBlocks
      S w h_bound M hM0 hM lα αChoice h_choice h_pointwise h_norm g gSeq hgSeq h_length
  -- Package the recursive blocks into a parameter sequence on the original data.
  exact
    infiniteLengthChoiceSequenceFromBlocks
      S w h_bound g gSeq cut hcutMono αBlock xBlock happrox hhead hnoise

/-- The exact-data part of the infinite branch only needs the five
stagewise bounds from the synchronized stage package. -/
private theorem exactDataConvergesFromStagePackage
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αChoice : ℝ → ι)
    (g : K.range) (δStage : ℕ → ℝ) (xStage : ℕ → K.kerᗮ)
    (happrox :
      ∀ n, ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xStage n : H₁)‖ ≤ (1 / 4 : ℝ) ^ n)
    (hdata :
      ∀ n, ‖(g : H₂) - K (xStage n : H₁)‖ ≤ δStage n)
    (hhead :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δStage n))
              (K (xStage n : H₁)) -
            (xStage n : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n)
    (hnorm :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δStage n))‖ * δStage n ≤
          (1 / 4 : ℝ) ^ n) :
    Tendsto
      (fun n ↦
        S.reconstructionFamily w h_bound (αChoice (δStage n)) (g : H₂))
      atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  have htail :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δStage n)) (g : H₂) -
            S.reconstructionFamily w h_bound (αChoice (δStage n))
              (K (xStage n : H₁))‖ ≤
          (1 / 4 : ℝ) ^ n := by
    intro n
    -- The datum-tail part is the operator-norm estimate plus the stage-package radius bound.
    calc
      ‖S.reconstructionFamily w h_bound (αChoice (δStage n)) (g : H₂) -
          S.reconstructionFamily w h_bound (αChoice (δStage n))
            (K (xStage n : H₁))‖
          ≤ ‖S.reconstructionFamily w h_bound (αChoice (δStage n))‖ *
              ‖(g : H₂) - K (xStage n : H₁)‖ := by
            simpa only [dist_eq_norm] using
              (S.reconstructionFamily w h_bound (αChoice (δStage n))).dist_le_opNorm (g : H₂) (K (xStage n : H₁))
      _ ≤ ‖S.reconstructionFamily w h_bound (αChoice (δStage n))‖ * δStage n := by
            exact mul_le_mul_of_nonneg_left (hdata n) (norm_nonneg _)
      _ ≤ (1 / 4 : ℝ) ^ n := hnorm n
  -- Feed the synchronized stage package into the existing exact-data convergence consumer.
  simpa using
    exactDataConvergesFromNormalizedSchedule
      S w h_bound (fun n ↦ αChoice (δStage n)) g xStage happrox htail hhead

/-- Once the infinite-branch stage package is available, the
cutoff construction lifts it from exact data to the original noisy sequence. -/
private theorem infiniteLengthChoiceSequenceFromStagePackage
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (αChoice : ℝ → ι)
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂)))
    (δStage : ℕ → ℝ) (xStage : ℕ → K.kerᗮ)
    (hδStagePos : ∀ n, 0 < δStage n)
    (happrox :
      ∀ n, ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xStage n : H₁)‖ ≤ (1 / 4 : ℝ) ^ n)
    (hdata :
      ∀ n, ‖(g : H₂) - K (xStage n : H₁)‖ ≤ δStage n)
    (hhead :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δStage n))
              (K (xStage n : H₁)) -
            (xStage n : H₁)‖ ≤
          (1 / 4 : ℝ) ^ n)
    (hnorm :
      ∀ n,
        ‖S.reconstructionFamily w h_bound (αChoice (δStage n))‖ * δStage n ≤
          (1 / 4 : ℝ) ^ n) :
    ∃ αSeq : ℕ → ι,
      Tendsto
        (fun n ↦
          S.reconstructionFamily w h_bound (αSeq n) (gSeq n))
        atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  obtain ⟨cut, hcutMono, hcutTail⟩ :=
    existsIncreasingTailCutoff gSeq hgSeq δStage hδStagePos
  obtain ⟨stageOf, hstageTendsto, hstageCut⟩ :=
    existsStageIndexFromCutoff cut hcutMono
  let αSeq : ℕ → ι := fun k ↦ αChoice (δStage (stageOf k))
  refine ⟨αSeq, ?_⟩
  have hexactStage :
      Tendsto
        (fun n ↦
          S.reconstructionFamily w h_bound (αChoice (δStage n)) (g : H₂))
        atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
    -- The synchronized stage package already gives convergence on exact data.
    exact
      exactDataConvergesFromStagePackage
        S w h_bound αChoice g δStage xStage happrox hdata hhead hnorm
  have hexact :
      Tendsto
        (fun k ↦ S.reconstructionFamily w h_bound (αSeq k) (g : H₂))
        atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
    -- Compose the exact-data convergence with the stage selector built from the cutoff.
    change
      Tendsto
        ((fun n ↦ S.reconstructionFamily w h_bound (αChoice (δStage n)) (g : H₂)) ∘ stageOf)
        atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁))
    exact hexactStage.comp hstageTendsto
  have hpow :
      Tendsto (fun k ↦ (1 / 4 : ℝ) ^ stageOf k) atTop (𝓝 (0 : ℝ)) := by
    -- The blockwise selector still tends to infinity, so the geometric tail remains vanishing.
    exact
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hstageTendsto
  have hnoiseNorm :
      Tendsto
        (fun k ↦
          ‖S.reconstructionFamily w h_bound (αSeq k) (gSeq k) -
              S.reconstructionFamily w h_bound (αSeq k) (g : H₂)‖)
        atTop (𝓝 0) := by
    have hbound :
        ∀ᶠ k : ℕ in atTop,
          ‖S.reconstructionFamily w h_bound (αSeq k) (gSeq k) -
              S.reconstructionFamily w h_bound (αSeq k) (g : H₂)‖ ≤
            (1 / 4 : ℝ) ^ stageOf k := by
      filter_upwards [hstageCut] with k hk
      -- Once `k` has passed the chosen cutoff, the noisy datum lies inside the matching stage ball.
      calc
        ‖S.reconstructionFamily w h_bound (αSeq k) (gSeq k) -
            S.reconstructionFamily w h_bound (αSeq k) (g : H₂)‖
            ≤ ‖S.reconstructionFamily w h_bound (αSeq k)‖ * ‖gSeq k - (g : H₂)‖ := by
              simpa only [dist_eq_norm, αSeq] using
                (S.reconstructionFamily w h_bound (αSeq k)).dist_le_opNorm (gSeq k) (g : H₂)
        _ ≤ ‖S.reconstructionFamily w h_bound (αSeq k)‖ * δStage (stageOf k) := by
              exact mul_le_mul_of_nonneg_left (hcutTail (stageOf k) k hk) (norm_nonneg _)
        _ ≤ (1 / 4 : ℝ) ^ stageOf k := by
              simpa [αSeq] using hnorm (stageOf k)
    -- Squeeze the noisy perturbation by the geometric envelope selected through `stageOf`.
    exact
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds
        hpow
        (Filter.Eventually.of_forall fun k ↦ norm_nonneg _)
        hbound
  have hnoise :
      Tendsto
        (fun k ↦
          S.reconstructionFamily w h_bound (αSeq k) (gSeq k) -
            S.reconstructionFamily w h_bound (αSeq k) (g : H₂))
        atTop (𝓝 (0 : H₁)) := by
    -- Convert the norm convergence of the noisy part back to vector convergence.
    exact tendsto_zero_iff_norm_tendsto_zero.2 hnoiseNorm
  -- Add the vanishing noisy perturbation to the exact-data convergence.
  simpa [αSeq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    hnoise.add hexact

/-- Every convergent noisy data sequence admits a parameter choice
for which the reconstructions converge to the kernel-orthogonal inverse image. -/
theorem exists_tendsto_reconstructionFamily
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (g : K.range) (gSeq : ℕ → H₂)
    (hgSeq : Tendsto gSeq atTop (𝓝 (g : H₂))) :
    ∃ αSeq : ℕ → ι,
      Tendsto
        (fun n ↦
          S.reconstructionFamily w h_bound (αSeq n) (gSeq n))
        atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  by_cases h_length : S.length = ⊤
  · -- Use the diagonal construction for infinite singular length.
    exact
      existsChoiceSequenceForSeqClause_infinite
        S w h_bound M hM0 hM lα αChoice h_choice h_pointwise h_norm g gSeq hgSeq h_length
  · let δBuf : ℕ → ℝ := fun n ↦ ‖gSeq n - (g : H₂)‖ + (1 / 4 : ℝ) ^ n
    let αSeq : ℕ → ι := fun n ↦ αChoice (δBuf n)
    refine ⟨αSeq, ?_⟩
    have hexact :
        Tendsto
          (fun n ↦ S.reconstructionFamily w h_bound (αSeq n) (g : H₂))
          atTop (𝓝 (K.kerOrthogonalEquivRange.symm g : H₁)) := by
      -- In finite singular length, the raw buffered choice already gives exact-data convergence.
      simpa [αSeq, δBuf] using
        finiteLengthExactDataConvergesAlongBufferedChoice
          S w h_bound lα αChoice h_choice h_pointwise g gSeq hgSeq h_length
    have hnoise :
        Tendsto
          (fun n ↦
            S.reconstructionFamily w h_bound (αSeq n) (gSeq n) -
              S.reconstructionFamily w h_bound (αSeq n) (g : H₂))
          atTop (𝓝 (0 : H₁)) := by
      -- The same buffered choice also drives the purely noisy perturbation to `0`.
      exact
        tendsto_zero_iff_norm_tendsto_zero.2 <|
          by simpa [αSeq, δBuf] using
            bufferedChoiceNoiseBound_tendstoZero
              S w h_bound αChoice h_norm g gSeq hgSeq
    -- Combine the exact-data convergence with the vanishing noisy perturbation.
    simpa [αSeq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hnoise.add hexact

/-- A filter reconstruction family converges to the kernel-orthogonal inverse on the range if
its multipliers are uniformly bounded and tend pointwise to one, the parameter choice tends to
the limiting filter from positive noise scales, and the operator norm times the noise scale
tends to zero. -/
theorem reconstructionFamily_convergesTo_rangeInverse
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_norm :
      Tendsto
        (fun δ ↦ ‖S.reconstructionFamily w h_bound (αChoice δ)‖ * δ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    FilterRegularization.ConvergesTo K
      (fun α g ↦ S.reconstructionFamily w h_bound α g)
      (fun g ↦ (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  -- Build the regularization scheme from continuity of each operator and the sequence criterion.
  refine
    FilterRegularization.ConvergesTo.ofContinuousAndSeq
      K
      (fun α g ↦ S.reconstructionFamily w h_bound α g)
      (fun g ↦ (K.kerOrthogonalEquivRange.symm g : H₁))
      ?_
      ?_
  · intro α
    -- Continuity follows from the already established linearity of the reconstruction family.
    exact
      FilterRegularization.IsLinear.continuous
        (reconstructionFamily_isLinear S w h_bound)
        α
  · intro g gSeq hgSeq
    exact
      exists_tendsto_reconstructionFamily
        S w h_bound M hM0 hM lα αChoice h_choice h_pointwise h_norm g gSeq hgSeq

end ContinuousLinearMap.SingularSystem
