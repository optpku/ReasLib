/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import ReasLib.Analysis.Real.FiniteSum
public import ReasLib.Probability.Moments.MGF
public import ReasLib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected maxima from cumulant-generating functions

A common cumulant-generating function bound at a positive tilt controls the
expected maximum over a nonempty finite family. A common quadratic bound gives
an optimized estimate in terms of the logarithm of the family's cardinality.
-/

public section

open MeasureTheory Real
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

namespace ProbabilityTheory

/-- For a nonempty finite family of measurable, integrable random variables,
a common CGF bound `a` at a positive tilt `l` bounds the expected maximum by
`(1 / l) * (log s.card + a)`, provided the tilted exponentials are integrable. -/
lemma expected_max_of_cgf_bound_at {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {s : Finset ι} (hs : s.Nonempty)
    {l a : ℝ} (hl : 0 < l)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_int_basic : ∀ i ∈ s, Integrable (X i) μ)
    (hX_cgf : ∀ i ∈ s, cgf (X i) μ l ≤ a)
    (hX_int_exp : ∀ i ∈ s, Integrable (fun ω => exp (l * X i ω)) μ) :
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤ (1 / l) * (log s.card + a) := by
  set d := s.card with hd_def
  have hd_pos : 0 < d := Finset.card_pos.mpr hs
  have hsup_int : Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ := by
    refine Integrable.mono (integrable_finsetSum s (fun i hi => (hX_int_basic i hi).abs)) ?_ ?_
    · convert (Finset.measurable_sup' hs (fun i hi => hX_meas i hi)).aestronglyMeasurable using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      have h_sum_nonneg : 0 ≤ ∑ i ∈ s, |X i ω| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      rw [abs_of_nonneg h_sum_nonneg]
      convert abs_sup'_le_sum hs (fun i => X i ω) using 2
  have hMGF_bound : ∀ i ∈ s, ∫ ω, exp (l * X i ω) ∂μ ≤ exp a := by
    intro i hi
    change mgf (X i) μ l ≤ exp a
    rw [← exp_cgf (hX_int_exp i hi)]
    exact exp_le_exp.mpr (hX_cgf i hi)
  have hsum_int : Integrable (fun ω => ∑ i ∈ s, exp (l * X i ω)) μ :=
    integrable_finsetSum s fun i hi => hX_int_exp i hi
  have hsup_exp_bound :
      ∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ ≤ d * exp a := by
    calc
      ∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ
          ≤ ∫ ω, ∑ i ∈ s, exp (l * X i ω) ∂μ := by
            apply integral_mono_of_nonneg
            · exact ae_of_all μ fun _ => (exp_pos _).le
            · exact hsum_int
            · exact ae_of_all μ fun ω => exp_mul_sup'_le_sum hs (fun i => X i ω) l
      _ = ∑ i ∈ s, ∫ ω, exp (l * X i ω) ∂μ :=
            integral_finsetSum s fun i hi => hX_int_exp i hi
      _ ≤ ∑ i ∈ s, exp a := Finset.sum_le_sum fun i hi => hMGF_bound i hi
      _ = d * exp a := by simp [Finset.sum_const, hd_def]
  have hsup_exp_int : Integrable (fun ω => exp (l * s.sup' hs (fun i => X i ω))) μ := by
    apply Integrable.mono' hsum_int
    · apply Measurable.aestronglyMeasurable
      apply Measurable.exp
      apply Measurable.const_mul
      convert Finset.measurable_sup' hs (fun i hi => hX_meas i hi) using 1
      funext ω
      simp only [Finset.sup'_apply]
    · refine ae_of_all μ (fun ω => ?_)
      simp only [Real.norm_eq_abs]
      rw [abs_of_pos (exp_pos _)]
      exact exp_mul_sup'_le_sum hs (fun i => X i ω) l
  have hsup_exp_pos : 0 < ∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ :=
    integral_exp_pos hsup_exp_int
  have hlog_bound :
      log (∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ) ≤ log d + a := by
    calc
      log (∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ)
          ≤ log (d * exp a) := log_le_log hsup_exp_pos hsup_exp_bound
      _ = log d + log (exp a) := by
            rw [log_mul (by exact_mod_cast hd_pos.ne') (exp_pos a).ne']
      _ = log d + a := by rw [log_exp]
  calc
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
        ≤ (1 / l) * log (∫ ω, exp (l * s.sup' hs (fun i => X i ω)) ∂μ) :=
          mean_le_log_mgf hsup_int hl hsup_exp_int
    _ ≤ (1 / l) * (log d + a) := by
          exact mul_le_mul_of_nonneg_left hlog_bound (le_of_lt (one_div_pos.mpr hl))
    _ = (1 / l) * (log s.card + a) := by rw [hd_def]

end ProbabilityTheory

/-- For at least two measurable, integrable random variables with integrable exponential
tilts and a common quadratic CGF bound with positive scale `σ`, the expected signed
maximum over `s` is at most `σ * sqrt (2 * log s.card)`. -/
theorem expected_max_subGaussian {ι : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    {s : Finset ι} (hs : s.Nonempty) (hs_card : 2 ≤ s.card)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_int_basic : ∀ i ∈ s, Integrable (X i) μ)
    (hX_sgb : ∀ i ∈ s, ∀ t, ProbabilityTheory.cgf (X i) μ t ≤ t^2 * σ^2 / 2)
    (hX_int_exp : ∀ i ∈ s, ∀ t, Integrable (fun ω => exp (t * X i ω)) μ) :
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤ σ * sqrt (2 * log s.card) := by
  -- Setup: n = |s|, t_opt = √(2 log n) / σ
  set n := s.card
  have hn_ge2 : 2 ≤ n := hs_card
  have hlogn_pos : 0 < log n := log_pos (by exact_mod_cast hn_ge2)
  set t_opt := sqrt (2 * log n) / σ with ht_def
  have ht_pos : 0 < t_opt := div_pos (sqrt_pos.mpr (by positivity)) hσ

  -- Algebraic identity: (1/t_opt) * (log n + t_opt²σ²/2) = σ√(2 log n)
  have h_algebra : (1/t_opt) * (log n + t_opt^2 * σ^2 / 2) = σ * sqrt (2 * log n) := by
    rw [ht_def]
    have h1 : (sqrt (2 * log n) / σ)^2 = (2 * log n) / σ^2 := by
      rw [div_pow, sq_sqrt (by positivity : 0 ≤ 2 * log n)]
    calc (1 / (sqrt (2 * log n) / σ)) * (log n + (sqrt (2 * log n) / σ)^2 * σ^2 / 2)
      _ = (σ / sqrt (2 * log n)) * (log n + (2 * log n) / σ^2 * σ^2 / 2) := by rw [one_div, inv_div, h1]
      _ = (σ / sqrt (2 * log n)) * (log n + log n) := by
          congr 1
          field_simp
      _ = (σ / sqrt (2 * log n)) * (2 * log n) := by ring
      _ = σ * (2 * log n / sqrt (2 * log n)) := by ring
      _ = σ * sqrt (2 * log n) := by
          congr 1
          have h2logn_pos : 0 < 2 * log n := by positivity
          have h2logn_nonneg : 0 ≤ 2 * log n := le_of_lt h2logn_pos
          rw [div_eq_iff (sqrt_ne_zero'.mpr h2logn_pos)]
          exact (mul_self_sqrt h2logn_nonneg).symm

  calc
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ
        ≤ (1 / t_opt) * (log n + t_opt ^ 2 * σ ^ 2 / 2) :=
          ProbabilityTheory.expected_max_of_cgf_bound_at hs ht_pos hX_meas hX_int_basic
            (fun i hi => hX_sgb i hi t_opt) (fun i hi => hX_int_exp i hi t_opt)
    _ = σ * sqrt (2 * log n) := h_algebra

namespace ProbabilityTheory

open scoped Classical

noncomputable section

/-- At every real tilt `t`, the MGF of the maximum of `M > 0` variables with a common
sub-Gaussian variance proxy `σ_sq` is at most `M * exp (σ_sq * t^2 / 2)`. -/
lemma mgf_max_fin_le {α : Type*} [MeasurableSpace α]
  {M : ℕ} (hM : 0 < M)
  {Y : Fin M → α → ℝ} {σ_sq : ℝ} {μ : Measure α} [IsProbabilityMeasure μ]
  (h_sg : ∀ k, IsSubGaussian (Y k) σ_sq μ) (t : ℝ) :
  ∫ x, Real.exp (t * (⨆ k, Y k x)) ∂μ ≤ M * Real.exp (σ_sq * t^2 / 2) := by

  have h_max_exp_bound : ∫ x, Real.exp (t * ⨆ k, Y k x) ∂μ ≤ ∑ k, ∫ x, Real.exp (t * Y k x) ∂μ := by
    rw [ ← MeasureTheory.integral_finsetSum ];
    · refine' MeasureTheory.integral_mono_of_nonneg _ _ _;
      · exact Filter.Eventually.of_forall fun x => Real.exp_nonneg _;
      · refine' MeasureTheory.integrable_finsetSum _ fun i _ => _;
        exact (h_sg i).integrable_exp_mul t;
      · filter_upwards [ ] with x;

        have h_max_exp : Real.exp (t * ⨆ k, Y k x) ≤ ∑ k, Real.exp (t * Y k x) := by
          have h_max : ∃ k, Y k x = ⨆ k, Y k x := by
            simpa [sSup_range] using
              (IsCompact.sSup_mem
                (isCompact_range <| show Continuous fun k => Y k x from by continuity)
                (Set.nonempty_of_mem <| Set.mem_range_self ⟨0, hM⟩))
          exact le_trans ( by rw [ ← h_max.choose_spec ] ) ( Finset.single_le_sum ( fun k _ => Real.exp_nonneg ( t * Y k x ) ) ( Finset.mem_univ _ ) );
        exact h_max_exp;
    · exact fun k _ => (h_sg k).integrable_exp_mul t;

  have h_sub_gaussian_bound : ∀ k, ∫ x, Real.exp (t * Y k x) ∂μ ≤ Real.exp (σ_sq * t^2 / 2) := by
    intro k
    obtain ⟨hσ_sq, hYk⟩ := h_sg k
    have h_exp_bound : ∫ x, Real.exp (t * Y k x) ∂μ ≤ Real.exp (σ_sq * t^2 / 2) := by
      change ProbabilityTheory.mgf (Y k) μ t ≤ Real.exp (σ_sq * t^2 / 2)
      convert hYk.mgf_le t using 2
      change σ_sq * t ^ 2 / 2 = σ_sq * t ^ 2 / 2
      rfl
    exact h_exp_bound;
  calc
    ∫ x, Real.exp (t * ⨆ k, Y k x) ∂μ
        ≤ ∑ k, ∫ x, Real.exp (t * Y k x) ∂μ := h_max_exp_bound
    _ ≤ ∑ _k : Fin M, Real.exp (σ_sq * t^2 / 2) :=
        Finset.sum_le_sum fun k _ => h_sub_gaussian_bound k
    _ = M * Real.exp (σ_sq * t^2 / 2) := by simp

/-- The expected maximum of `M > 0` sub-Gaussian variables with common nonnegative variance
proxy `σ_sq` is at most `sqrt (2 * σ_sq * log M)`. -/
lemma expected_max_fin_le_of_subGaussian
  {α : Type*} [MeasurableSpace α]
  {M : ℕ} (hM : 0 < M)
  {Y : Fin M → α → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : Measure α} [IsProbabilityMeasure μ]
  (h_sg : ∀ k, IsSubGaussian (Y k) σ_sq μ) :
  ∫ x, (⨆ k, Y k x) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log M) := by

  have h_max_bound : ∀ t > 0, ∫ x, (⨆ k, Y k x) ∂μ ≤ (Real.log M) / t + σ_sq * t / 2 := by
    intro t ht
    have h_jensen : Real.exp (t * (∫ x, (⨆ k, Y k x) ∂μ)) ≤ ∫ x, Real.exp (t * (⨆ k, Y k x)) ∂μ := by
      by_cases h_integrable : MeasureTheory.Integrable (fun x => ⨆ k, Y k x) μ;
      · have h_jensen : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := by
          exact convexOn_exp;
        have h_jensen : Real.exp (∫ x, t * (⨆ k, Y k x) ∂μ) ≤ ∫ x, Real.exp (t * (⨆ k, Y k x)) ∂μ := by
          apply_rules [ h_jensen.map_integral_le ];
          · exact Real.continuousOn_exp;
          · exact isClosed_univ;
          · exact Filter.Eventually.of_forall fun x => Set.mem_univ _;
          · exact h_integrable.const_mul t;
          · have h_integrable_exp : ∀ k, MeasureTheory.Integrable (fun x => Real.exp (t * Y k x)) μ := by
              exact fun k => (h_sg k).integrable_exp_mul t;
            refine' MeasureTheory.Integrable.mono' ( MeasureTheory.integrable_finsetSum _ fun k _ => h_integrable_exp k ) _ _;
            exact Finset.univ;
            · exact Real.continuous_exp.comp_aestronglyMeasurable ( h_integrable.aestronglyMeasurable.const_mul _ );
            · filter_upwards [ ] with x;
              rcases M with ( _ | _ | M ) <;> simp_all +decide [ Fin.sum_univ_succ ];

              have h_exp_sup : Real.exp (t * ⨆ k, Y k x) ≤ ∑ k : Fin (M + 2), Real.exp (t * Y k x) := by
                have h_exp_sup : ∃ k, Y k x = ⨆ k, Y k x := by
                  exact exists_eq_ciSup_of_finite;
                exact le_trans ( by rw [ ← h_exp_sup.choose_spec ] ) ( Finset.single_le_sum ( fun k _ => Real.exp_nonneg ( t * Y k x ) ) ( Finset.mem_univ _ ) );
              exact h_exp_sup.trans_eq ( by rw [ Fin.sum_univ_succ, Fin.sum_univ_succ ] ; simp +decide );
        simpa only [ MeasureTheory.integral_const_mul ] using h_jensen;
      · have h_integrable : ∀ k, MeasureTheory.Integrable (fun x => Y k x) μ := by
          intro k
          have := h_sg k
          obtain ⟨hσ_sq, h_mgf⟩ := this
          have h_integrable : MeasureTheory.Integrable (fun x => Y k x) μ := by
            have := h_mgf.integrable_exp_mul;
            have := this 1;
            refine' MeasureTheory.Integrable.mono' _ _ _;
            exact fun ω => Real.exp ( Y k ω ) + Real.exp ( -Y k ω );
            · exact MeasureTheory.Integrable.add ( by simpa using this ) ( by simpa using ‹∀ t : ℝ, MeasureTheory.Integrable ( fun ω => Real.exp ( t * Y k ω ) ) μ› ( -1 ) );
            · have := h_mgf.aestronglyMeasurable;
              exact this;
            · filter_upwards [ ] with ω using abs_le.mpr ⟨ by linarith [ Real.add_one_le_exp ( Y k ω ), Real.add_one_le_exp ( -Y k ω ), Real.exp_pos ( Y k ω ), Real.exp_pos ( -Y k ω ) ], by linarith [ Real.add_one_le_exp ( Y k ω ), Real.add_one_le_exp ( -Y k ω ), Real.exp_pos ( Y k ω ), Real.exp_pos ( -Y k ω ) ] ⟩
          exact h_integrable;
        have h_integrable : MeasureTheory.Integrable (fun x => ⨆ k, Y k x) μ := by
          refine' MeasureTheory.Integrable.mono' _ _ _;
          refine' fun x => ∑ k, |Y k x|;
          · exact MeasureTheory.integrable_finsetSum _ fun k _ => MeasureTheory.Integrable.abs ( h_integrable k );
          · have h_integrable : ∀ k, MeasureTheory.AEStronglyMeasurable (fun x => Y k x) μ := by
              exact fun k => ( h_integrable k |> MeasureTheory.Integrable.aestronglyMeasurable );
            have h_integrable : ∀ {f : Fin M → α → ℝ}, (∀ k, MeasureTheory.AEStronglyMeasurable (fun x => f k x) μ) → MeasureTheory.AEStronglyMeasurable (fun x => ⨆ k, f k x) μ := by
              intro f hf;
              choose g hg using hf;
              refine' ⟨ fun x => ⨆ k, g k x, _, _ ⟩;
              · exact (Measurable.iSup fun k => (hg k).1.measurable).stronglyMeasurable;
              · filter_upwards [ MeasureTheory.ae_all_iff.2 fun k => hg k |>.2 ] with x hx using by simp +decide [ hx ] ;
            exact h_integrable ‹_›;
          · filter_upwards [ ] with x;
            refine' abs_le.mpr ⟨ _, _ ⟩;
            · exact le_trans ( neg_le_neg ( Finset.single_le_sum ( fun k _ => abs_nonneg ( Y k x ) ) ( Finset.mem_univ ⟨ 0, hM ⟩ ) ) ) ( le_trans ( neg_le_of_abs_le ( by simp +decide ) ) ( le_ciSup ( Finite.bddAbove_range fun k => Y k x ) ⟨ 0, hM ⟩ ) );
            · convert ciSup_le fun k => show Y k x ≤ ∑ k, |Y k x| from le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun a _ => abs_nonneg ( Y a x ) ) ( Finset.mem_univ k ) ) using 1;
              exact ⟨ ⟨ 0, hM ⟩ ⟩;
        contradiction;

    have h_mgf_bound : ∫ x, Real.exp (t * (⨆ k, Y k x)) ∂μ ≤ M * Real.exp (σ_sq * t^2 / 2) := by
      convert ProbabilityTheory.mgf_max_fin_le hM h_sg t using 1;
    have := Real.log_le_log ( by positivity ) ( h_jensen.trans h_mgf_bound );
    rw [ Real.log_mul ( by positivity ) ( by positivity ), Real.log_exp, Real.log_exp ] at this ; rw [ div_add_div, le_div_iff₀ ] <;> nlinarith;
  by_cases hσ_pos : 0 < σ_sq;
  · by_cases hM_one : M = 1 <;> simp_all +decide [ div_eq_mul_inv ];
    · contrapose! h_max_bound;
      exact ⟨ ( ∫ x, ⨆ k, Y k x ∂μ ) / σ_sq, div_pos h_max_bound hσ_pos, by ring_nf; nlinarith [ mul_inv_cancel₀ hσ_pos.ne' ] ⟩;
    · convert h_max_bound ( Real.sqrt ( 2 * Real.log M / σ_sq ) ) ( by exact Real.sqrt_pos.mpr ( div_pos ( mul_pos zero_lt_two ( Real.log_pos ( mod_cast lt_of_le_of_ne hM ( Ne.symm hM_one ) ) ) ) hσ_pos ) ) using 1 ; ring_nf ; norm_num [ hσ_pos.le, hσ_pos.ne' ] ; ring_nf ; norm_num [ hσ_pos.le, hσ_pos.ne', hM.ne' ] ;
      have hlog_pos : 0 < Real.log M := by
        exact Real.log_pos (mod_cast lt_of_le_of_ne hM (Ne.symm hM_one))
      have hsqrtσ_pos : 0 < Real.sqrt σ_sq := Real.sqrt_pos.mpr hσ_pos
      have hsqrtlog_pos : 0 < Real.sqrt (Real.log M) := Real.sqrt_pos.mpr hlog_pos
      field_simp [hσ_pos.ne', hsqrtσ_pos.ne', hsqrtlog_pos.ne']
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), Real.sq_sqrt hσ_pos.le, Real.sq_sqrt hlog_pos.le]
      ring
  · norm_num [ show σ_sq = 0 by linarith ] at *;
    contrapose! h_max_bound;
    exact ⟨ ( Real.log M + 1 ) / ( ∫ x, ⨆ k, Y k x ∂μ ), div_pos ( add_pos_of_nonneg_of_pos ( Real.log_nonneg ( Nat.one_le_cast.2 hM ) ) zero_lt_one ) h_max_bound, by rw [ div_div_eq_mul_div, div_lt_iff₀ ] <;> nlinarith [ Real.log_nonneg ( Nat.one_le_cast.2 hM ) ] ⟩

/-- The expected maximum of the absolute values of a nonempty finite family with common
sub-Gaussian variance proxy `σ_sq` is at most `sqrt (2 * σ_sq * log (2 * Fintype.card ι))`. -/
lemma expected_max_abs_le_of_subGaussian
  {Ω : Type*} [MeasurableSpace Ω]
  {ι : Type*} [Fintype ι] [Nonempty ι]
  {Y : ι → Ω → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  (h_sg : ∀ i, IsSubGaussian (Y i) σ_sq μ) :
  ∫ ω, (⨆ i, |Y i ω|) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (2 * Fintype.card ι)) := by

    set Z : (ι ⊕ ι) → Ω → ℝ := fun i ω => Sum.elim (fun i => Y i ω) (fun i => -Y i ω) i;
    have hZ_subgaussian : ∀ i, IsSubGaussian (Z i) σ_sq μ := by
      intro i
      rcases i with i | i
      · exact h_sg i
      · rcases h_sg i with ⟨hσi, hYi⟩
        exact ⟨hσi, by
          change HasSubgaussianMGF (-Y i) ⟨σ_sq, hσi⟩ μ
          exact hYi.neg⟩

    have h_metric_entropy_bound : ∫ ω, ⨆ i, Z i ω ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (Fintype.card (ι ⊕ ι))) := by
      convert ProbabilityTheory.expected_max_fin_le_of_subGaussian _ _ _;
      any_goals assumption;
      any_goals exact fun i ω => Z ( Fintype.equivFin ( ι ⊕ ι ) |>.symm i ) ω;
      · rw [ ← Equiv.iSup_comp ( Fintype.equivFin ( ι ⊕ ι ) |> Equiv.symm ) ];
      · exact Fintype.card_pos_iff.mpr ⟨ Sum.inl ( Classical.arbitrary ι ) ⟩;
      · exact fun k => hZ_subgaussian _;
    convert h_metric_entropy_bound using 3 <;> norm_num [ two_mul ];
    rw [ @ciSup_eq_of_forall_le_of_forall_lt_exists_gt ];
    · intro i; exact (by
      exact max_le ( le_ciSup ( Finite.bddAbove_range fun i => Z i _ ) ( Sum.inl i ) ) ( le_ciSup ( Finite.bddAbove_range fun i => Z i _ ) ( Sum.inr i ) ));
    · intro w hw;
      contrapose! hw;
      convert ciSup_le _;
      · exact Sum.nonemptyRight;
      · rintro ( i | i ) <;> [ exact le_trans ( le_abs_self _ ) ( hw i ) ; exact le_trans ( neg_le_abs _ ) ( hw i ) ]

/-- For a nonempty finite index type, the expected maximum under a common sub-Gaussian
variance proxy `σ_sq` is at most `sqrt (2 * σ_sq * log (Fintype.card ι))`. -/
lemma expected_max_le_of_subGaussian
  {α : Type*} [MeasurableSpace α]
  {ι : Type*} [Fintype ι] [Nonempty ι]
  {Y : ι → α → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : Measure α} [IsProbabilityMeasure μ]
  (h_sg : ∀ i, IsSubGaussian (Y i) σ_sq μ) :
  ∫ x, (⨆ i, Y i x) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (Fintype.card ι)) := by
    convert ( ProbabilityTheory.expected_max_fin_le_of_subGaussian _ _ _ );
    any_goals assumption;
    rotate_left;
    exact Fintype.card_pos;
    exact fun k => Y ( Fintype.equivFin ι |> Equiv.symm <| k );
    · exact fun k => h_sg _;
    · rw [ ← Equiv.iSup_comp ( Fintype.equivFin ι |> Equiv.symm ) ]

end

end ProbabilityTheory
