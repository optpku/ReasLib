/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Independence.IID
public import ReasLib.Probability.Independence.Measurable
public import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import ReasLib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Large jumps in i.i.d. sequences

For an i.i.d. real sequence with a nonintegrable common law, the absolute
tail probabilities summed over positive integer thresholds diverge. The
corresponding events are independent, so the second Borel–Cantelli lemma
gives infinitely many exceedances almost surely, also at every fixed
positive integer multiple of the thresholds.

For nonnegative i.i.d. variables with infinite mean, this yields an almost
sure extended-real limit superior of `+∞` for `Xₙ / n`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For a measurable i.i.d. real sequence, the events that the absolute value of coordinate
`n` exceeds `n + 1` are independent. -/
lemma iIndepSet_abs_gt_succ_of_isIID
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, Measurable (X n)) (hX_iid : IsIID X P) :
    iIndepSet (fun n ↦ {ω | (((n + 1 : ℕ) : ℝ)) < |X n ω|}) P := by
  -- Proof comment: compose the independent family with `abs` and then take threshold preimages.
  have h_abs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  refine iIndepFun.iIndepSet_preimage (μ := P) (Y := fun n ω ↦ |X n ω|) ?_ ?_
    (fun n ↦ Set.Ioi (((n + 1 : ℕ) : ℝ))) ?_
  · intro n
    exact h_abs.comp (hX_meas n)
  · exact hX_iid.iIndepFun.comp (fun _ ↦ abs) (fun _ ↦ h_abs)
  · intro n
    exact measurableSet_Ioi

/-- For a measurable i.i.d. real sequence with a nonintegrable initial coordinate, the sum of
the probabilities that the absolute value of coordinate `n` exceeds `n + 1` is infinite. -/
lemma tsum_measure_abs_gt_succ_eq_top_of_not_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, Measurable (X n)) (hX_iid : IsIID X P)
    (hX0_not_int : ¬ Integrable (X 0) P) :
    (∑' n : ℕ, P {ω | (((n + 1 : ℕ) : ℝ)) < |X n ω|}) = ⊤ := by
  have h_abs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  have hX0_aestronglyMeasurable : AEStronglyMeasurable (X 0) P :=
    (hX_iid.identDistrib 0 0).aemeasurable_fst.aestronglyMeasurable
  have hAbs_not_int : ¬ Integrable (fun ω ↦ |X 0 ω|) P := by
    intro hAbs_int
    have hX0_int : Integrable (X 0) P := by
      exact (integrable_norm_iff hX0_aestronglyMeasurable).1 <| by
        simpa [Real.norm_eq_abs] using hAbs_int
    exact hX0_not_int hX0_int
  have hAbs_eq_top :
      (∑' n : ℕ, P {ω | |X 0 ω| ∈ Set.Ioi (((n + 1 : ℕ) : ℝ))}) = ⊤ := by
    exact MeasureTheory.tsum_measure_strict_superlevel_succ_eq_top_of_not_integrable
      P (h_abs.comp (hX_meas 0))
      (Filter.Eventually.of_forall fun ω ↦ abs_nonneg (X 0 ω)) hAbs_not_int
  calc
    (∑' n : ℕ, P {ω | (((n + 1 : ℕ) : ℝ)) < |X n ω|})
        = ∑' n : ℕ, P {ω | |X 0 ω| ∈ Set.Ioi (((n + 1 : ℕ) : ℝ))} := by
            refine tsum_congr fun n ↦ ?_
            exact ((hX_iid.identDistrib n 0).comp h_abs).measure_mem_eq
              (s := Set.Ioi (((n + 1 : ℕ) : ℝ))) measurableSet_Ioi
    _ = ⊤ := hAbs_eq_top

/-- For a measurable i.i.d. real sequence with nonintegrable initial coordinate, the absolute
values after division by any fixed positive integer `m + 1` exceed `n + 1` infinitely often
almost surely by the second Borel–Cantelli lemma. -/
lemma ae_mem_limsup_scaled_abs_tail_of_not_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (m : ℕ)
    (hY_meas : ∀ n, Measurable (Y n)) (hY_iid : IsIID Y P)
    (hY0_not_integrable : ¬ Integrable (Y 0) P) :
    ∀ᵐ ω ∂P,
      ω ∈ limsup (fun n ↦ {ω | ((n + 1 : ℕ) : ℝ) < |Y n ω / (m + 1 : ℝ)|}) atTop := by
  let c : ℝ := m + 1
  let W : ℕ → Ω → ℝ := fun n ω ↦ Y n ω / c
  let B : ℕ → Set Ω := fun n ↦ {ω | ((n + 1 : ℕ) : ℝ) < |W n ω|}
  have hc : 0 < c := by
    -- Proof comment: the scaling constant is the positive level `m + 1`.
    positivity
  have hW_meas : ∀ n, Measurable (W n) := by
    -- Proof comment: dividing each coordinate by a fixed scalar preserves measurability.
    intro n
    simpa [W, c] using (hY_meas n).div_const c
  have hW_iid : IsIID W P := by
    refine ⟨?_, ?_⟩
    · -- Proof comment: independence is preserved under coordinatewise composition by the same
      -- measurable map.
      refine hY_iid.iIndepFun.comp (fun _ x ↦ x / c) ?_
      intro n
      exact measurable_id.div_const c
    · -- Proof comment: identical distribution is preserved under the same scalar division.
      intro i j
      simpa [W, c] using (hY_iid.identDistrib i j).div_const c
  have hW0_not_integrable : ¬ Integrable (W 0) P := by
    -- Proof comment: integrability of the scaled variable would imply integrability of `Y 0`
    -- after multiplying back by `c`.
    intro hW0_integrable
    have hW_mul_eq : (fun ω ↦ W 0 ω * c) = Y 0 := by
      funext ω
      dsimp [W]
      field_simp [hc.ne']
    have hY0_integrable : Integrable (Y 0) P := by
      simpa [hW_mul_eq] using hW0_integrable.mul_const c
    exact hY0_not_integrable hY0_integrable
  have hB_meas : ∀ n, MeasurableSet (B n) := by
    -- Proof comment: each tail event is the preimage of a strict upper ray under `|W n|`.
    intro n
    change MeasurableSet ((fun ω ↦ |W n ω|) ⁻¹' Set.Ioi (((n + 1 : ℕ) : ℝ)))
    simpa using (hW_meas n).norm measurableSet_Ioi
  have hB_indep : iIndepSet B P := by
    -- Proof comment: the large-jump events for the scaled i.i.d. family remain independent.
    simpa [B, W] using ProbabilityTheory.iIndepSet_abs_gt_succ_of_isIID P W hW_meas hW_iid
  have hB_tsum : (∑' n : ℕ, P (B n)) = ⊤ := by
    -- Proof comment: nonintegrability forces divergence of the large-jump probability series.
    simpa [B, W] using ProbabilityTheory.tsum_measure_abs_gt_succ_eq_top_of_not_integrable
      P W hW_meas hW_iid hW0_not_integrable
  have hB_limsup_one : P (limsup B atTop) = 1 := by
    -- Proof comment: apply the second Borel-Cantelli lemma to the independent tail events.
    simpa using ProbabilityTheory.measure_limsup_eq_one (μ := P) (s := B) hB_meas hB_indep hB_tsum
  exact (mem_ae_iff_prob_eq_one (μ := P) (MeasurableSet.measurableSet_limsup hB_meas)).2
    hB_limsup_one

omit [MeasurableSpace Ω] in
/-- On a nonnegative path in the limsup of the absolute tail events at scale `m + 1`,
the terms normalized by `n + 1` are frequently at least `m + 1`. -/
private lemma frequently_ge_normalized_of_mem_scaled_abs_tail_limsup
    {Y : ℕ → Ω → ℝ} {ω : Ω} {m : ℕ}
    (hnonneg : ∀ n, 0 ≤ Y n ω)
    (hω : ω ∈ limsup (fun n ↦ {ω | ((n + 1 : ℕ) : ℝ) < |Y n ω / (m + 1 : ℝ)|}) atTop) :
    ∃ᶠ n in atTop, ((((m + 1 : ℕ) : ℝ) : EReal)) ≤ (((Y n ω) / (n + 1 : ℝ)) : EReal) := by
  rw [mem_limsup_iff_frequently_mem] at hω
  refine hω.mono ?_
  intro n hn
  have hm_pos : 0 < (m + 1 : ℝ) := by positivity
  have hn_pos : 0 < (n + 1 : ℝ) := by positivity
  have hy_nonneg : 0 ≤ Y n ω / (m + 1 : ℝ) := by
    exact div_nonneg (hnonneg n) hm_pos.le
  have hn' : (n + 1 : ℝ) < Y n ω / (m + 1 : ℝ) := by
    simpa [abs_of_nonneg hy_nonneg] using hn
  have hscaled' : (n + 1 : ℝ) * (m + 1 : ℝ) < Y n ω := by
    exact (lt_div_iff₀ hm_pos).1 hn'
  have hscaled : (m + 1 : ℝ) * (n + 1 : ℝ) < Y n ω := by
    simpa [mul_comm] using hscaled'
  have hreal : (m + 1 : ℝ) < Y n ω / (n + 1 : ℝ) := by
    exact (lt_div_iff₀ hn_pos).2 hscaled
  have hEReal :
      ((((m + 1 : ℕ) : ℝ) : EReal)) <
        ((((Y n ω) / (n + 1 : ℝ) : ℝ) : EReal)) := by
    exact_mod_cast hreal
  exact le_of_lt hEReal

/-- Frequent lower bounds at every positive integer level force the extended-real limsup
of a sequence to be `⊤`. -/
private lemma ereal_limsup_eq_top_of_forall_nat_frequently_ge
    {u : ℕ → EReal}
    (hu : ∀ m : ℕ, ∃ᶠ n in atTop, ((((m + 1 : ℕ) : ℝ) : EReal)) ≤ u n) :
    limsup u atTop = ⊤ := by
  -- Proof comment: every real number lies below some integer level, and that level is below the
  -- limsup by the frequent-lower-bound hypothesis.
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  rcases exists_nat_gt y with ⟨m, hm⟩
  have hm_succ : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_self m
  have hm' : y < ((m + 1 : ℕ) : ℝ) := by
    exact lt_trans hm hm_succ
  have hlim : ((((m + 1 : ℕ) : ℝ) : EReal)) ≤ limsup u atTop :=
    le_limsup_of_frequently_le' (hu m)
  exact lt_of_lt_of_le (by exact_mod_cast hm') hlim

/-- For a real sequence whose positive-index coordinates are i.i.d., if `X 1` is almost surely
nonnegative and has infinite expectation, the extended-real limsup of `Xₙ / n` is almost surely
`⊤`. Identical distribution propagates nonnegativity to all positive-index coordinates. -/
theorem ae_limsup_div_succ_eq_top_of_not_integrable
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX1_nonneg : 0 ≤ᵐ[P] X 1) (hX1_not_integrable : ¬ Integrable (X 1) P) :
    ∀ᵐ ω ∂P, limsup (fun n ↦ (((X (n + 1) ω) / (n + 1 : ℝ)) : EReal)) atTop = ⊤ := by
  rcases hX_iid.exists_measurable_version with ⟨Y, hY_meas, hY_ae, hY_iid⟩
  have hY0_nonneg : 0 ≤ᵐ[P] Y 0 := by
    -- Proof comment: the measurable representative of `X 1` preserves the almost-sure
    -- nonnegativity assumption.
    filter_upwards [hX1_nonneg, hY_ae 0] with ω hω hEq
    simpa [hEq] using hω
  have hY_nonneg : ∀ n, 0 ≤ᵐ[P] Y n := by
    -- Proof comment: identical distribution transfers the almost-sure nonnegativity of `Y 0` to
    -- every coordinate.
    intro n
    exact (hY_iid.identDistrib 0 n).ae_mem_snd (t := Set.Ici (0 : ℝ)) measurableSet_Ici
      hY0_nonneg
  have hY0_not_integrable : ¬ Integrable (Y 0) P := by
    -- Proof comment: integrability of the measurable representative would transfer back to `X 1`.
    intro hY0_integrable
    exact hX1_not_integrable (hY0_integrable.congr (hY_ae 0))
  have hscaled_all :
      ∀ᵐ ω ∂P, ∀ m : ℕ,
        ω ∈ limsup (fun n ↦ {ω | ((n + 1 : ℕ) : ℝ) < |Y n ω / (m + 1 : ℝ)|}) atTop := by
    -- Proof comment: for each fixed level `m + 1`, the large-jump series diverges and
    -- Borel-Cantelli yields infinitely many exceedances almost surely.
    rw [ae_all_iff]
    intro m
    exact ae_mem_limsup_scaled_abs_tail_of_not_integrable P Y m hY_meas hY_iid
      hY0_not_integrable
  have hY_all : ∀ᵐ ω ∂P, ∀ n : ℕ, Y n ω = X (n + 1) ω := by
    -- Proof comment: package the coordinatewise measurable-replacement equalities into one
    -- full-measure event.
    exact ae_all_iff.2 hY_ae
  have hY_nonneg_all : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 ≤ Y n ω := by
    -- Proof comment: package the coordinatewise nonnegativity statements into one full-measure
    -- event as well.
    exact ae_all_iff.2 hY_nonneg
  filter_upwards [hscaled_all, hY_all, hY_nonneg_all] with ω hω hEq hnonneg
  have hY_top :
      limsup (fun n ↦ (((Y n ω) / (n + 1 : ℝ)) : EReal)) atTop = ⊤ := by
    -- Proof comment: every positive integer level is attained frequently by the normalized path.
    refine ereal_limsup_eq_top_of_forall_nat_frequently_ge ?_
    intro m
    exact frequently_ge_normalized_of_mem_scaled_abs_tail_limsup hnonneg (hω m)
  have hseq_eq :
      (fun n ↦ (((X (n + 1) ω) / (n + 1 : ℝ)) : EReal)) =
        fun n ↦ (((Y n ω) / (n + 1 : ℝ)) : EReal) := by
    -- Proof comment: after the probabilistic argument is complete, rewrite the measurable
    -- representatives back to the original coordinates.
    funext n
    rw [← hEq n]
  calc
    limsup (fun n ↦ (((X (n + 1) ω) / (n + 1 : ℝ)) : EReal)) atTop
        = limsup (fun n ↦ (((Y n ω) / (n + 1 : ℝ)) : EReal)) atTop := by
            exact congrArg (fun f ↦ limsup f atTop) hseq_eq
    _ = ⊤ := hY_top

end ProbabilityTheory
