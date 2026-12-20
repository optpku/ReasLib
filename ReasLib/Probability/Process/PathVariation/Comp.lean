/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathVariation.Weighted
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic variation under composition

Composing a continuous real path with a continuously differentiable
function preserves continuous dyadic quadratic variation. The bracket
of the composite at time `T` is the integral over `[0, T]` of the
squared derivative evaluated along the original path, against the
Lebesgue–Stieltjes measure of its bracket. The formula holds both for
chosen realizations of the brackets and for the canonical ones.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

noncomputable section

variable {G VG : ContinuousMap NNReal ℝ}

/-- The derivative weight `s ↦ (deriv f (G s)) ^ 2` is continuous on
`[0,∞)` when `f ∈ C¹(ℝ)` and `G` is continuous. -/
private lemma continuous_derivSq_comp
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (G : ContinuousMap NNReal ℝ) :
    Continuous fun s : NNReal ↦ (deriv f (G s)) ^ 2 := by
  -- Proof comment: `ContDiff ℝ 1` gives continuity of `deriv f`, and composition with `G`
  -- preserves continuity before squaring.
  exact (hf.continuous_deriv_one.comp G.continuous).pow 2

/-- The canonical Stieltjes measure of a continuous monotone path has no
atoms. -/
private lemma nullSingleton_stieltjesMeasure_of_continuous_monotone
    (V : ContinuousMap NNReal ℝ) (hmono : Monotone V) :
    NullSingletonClass (hmono.stieltjesFunction).measure := by
  have hstieltjes :
      (hmono.stieltjesFunction : NNReal → ℝ) = V := by
    -- Proof comment: continuity identifies the Stieltjes right-limit representative with the
    -- original path pointwise.
    funext x
    rw [Monotone.stieltjesFunction_eq]
    let hVcontWithinX : ContinuousWithinAt V (Set.Ici x) x :=
      (V.continuous.continuousAt).continuousWithinAt
    exact hVcontWithinX.rightLim_eq
  refine ⟨?_⟩
  intro a
  rw [StieltjesFunction.measure_singleton]
  have hvalue : hmono.stieltjesFunction a = V a := by
    -- Proof comment: specialize the pointwise identification of the Stieltjes function at `a`.
    simpa using congrFun hstieltjes a
  have hleft : Function.leftLim (hmono.stieltjesFunction) a = V a := by
    -- Proof comment: once the representative is rewritten back to `V`, left continuity of the
    -- continuous path removes the singleton jump.
    rw [hstieltjes]
    let hVcontWithinA : ContinuousWithinAt V (Set.Iic a) a :=
      (V.continuous.continuousAt).continuousWithinAt
    exact hVcontWithinA.leftLim_eq
  rw [hvalue, hleft, sub_self, ENNReal.ofReal_zero]

/-- The canonical Stieltjes primitive with density
`s ↦ (deriv f (G s)) ^ 2` is a continuous path. -/
private lemma continuous_stieltjesIntegral_derivSq_comp
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (G VG : ContinuousMap NNReal ℝ) (hmonoVG : Monotone VG) :
    Continuous
      (fun T : NNReal ↦
        ∫ s in Set.Icc 0 T, (deriv f (G s)) ^ 2 ∂((hmonoVG.stieltjesFunction).measure)) := by
  let w : NNReal → ℝ := fun s ↦ (deriv f (G s)) ^ 2
  let μ : Measure NNReal := (hmonoVG.stieltjesFunction).measure
  have hw : Continuous w := continuous_derivSq_comp f hf G
  have hμ_nullSingleton : NullSingletonClass μ := by
    simpa [μ] using nullSingleton_stieltjesMeasure_of_continuous_monotone VG hmonoVG
  have hrepr :
      (fun T : NNReal ↦ ∫ s in Set.Icc 0 T, w s ∂μ) =
        fun T : NNReal ↦ ∫ s, Set.indicator (Set.Icc 0 T) w s ∂μ := by
    -- Proof comment: rewrite each truncated primitive as the unrestricted integral of the
    -- matching interval indicator.
    funext T
    rw [MeasureTheory.integral_indicator measurableSet_Icc]
  rw [hrepr]
  rw [continuous_iff_continuousAt]
  intro T₀
  obtain ⟨C, hC⟩ :
      ∃ C : ℝ, ∀ s ∈ Set.Icc (0 : NNReal) (T₀ + 1), ‖w s‖ ≤ C :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : NNReal) (T₀ + 1))).exists_bound_of_continuousOn
      hw.continuousOn
  have hC_nonneg : 0 ≤ C := by
    have hzero_mem : (0 : NNReal) ∈ Set.Icc (0 : NNReal) (T₀ + 1) := by
      constructor
      · rfl
      · exact bot_le
    exact le_trans (norm_nonneg _) (hC 0 hzero_mem)
  let bound : NNReal → ℝ := Set.indicator (Set.Icc (0 : NNReal) (T₀ + 1)) (fun _ ↦ C)
  have hbound_integrableOn :
      IntegrableOn (fun _ : NNReal ↦ C) (Set.Icc (0 : NNReal) (T₀ + 1)) μ := by
    refine Measure.integrableOn_of_bounded
      (μ := μ) (s := Set.Icc (0 : NNReal) (T₀ + 1))
      ?_ (by fun_prop) (M := C) ?_
    · exact (measure_Icc_lt_top (μ := μ) (a := (0 : NNReal)) (b := T₀ + 1)).ne
    · filter_upwards [MeasureTheory.ae_restrict_mem (μ := μ) measurableSet_Icc] with s hs
      simp [Real.norm_eq_abs, abs_of_nonneg hC_nonneg]
  have hbound_integrable : Integrable bound μ := by
    -- Proof comment: the dominating function is the constant bound restricted to the compact
    -- interval `[0, T₀ + 1]`.
    exact (integrable_indicator_iff measurableSet_Icc).2 hbound_integrableOn
  have hF_meas :
      ∀ᶠ T in 𝓝 T₀,
        AEStronglyMeasurable (Set.indicator (Set.Icc 0 T) w) μ := by
    exact Filter.Eventually.of_forall fun T ↦ hw.aestronglyMeasurable.indicator measurableSet_Icc
  have h_bound :
      ∀ᶠ T in 𝓝 T₀,
        ∀ᵐ s ∂μ, ‖Set.indicator (Set.Icc 0 T) w s‖ ≤ bound s := by
    have hT₀_lt : T₀ < T₀ + 1 := by
      exact lt_add_of_pos_right T₀ zero_lt_one
    filter_upwards [Iio_mem_nhds hT₀_lt] with T hT
    filter_upwards with s
    by_cases hsT : s ∈ Set.Icc (0 : NNReal) T
    · have hsBound : s ∈ Set.Icc (0 : NNReal) (T₀ + 1) := by
        constructor
        · exact hsT.1
        · exact le_trans hsT.2 (le_of_lt hT)
      simpa [bound, hsT, hsBound] using hC s hsBound
    · by_cases hsBound : s ∈ Set.Icc (0 : NNReal) (T₀ + 1)
      · simpa [bound, hsT, hsBound] using hC_nonneg
      · simp [bound, hsT, hsBound]
  have h_lim :
      ∀ᵐ s ∂μ,
        Tendsto (fun T : NNReal ↦ Set.indicator (Set.Icc 0 T) w s) (𝓝 T₀)
          (𝓝 (Set.indicator (Set.Icc 0 T₀) w s)) := by
    have hsingleton : μ {T₀} = 0 := hμ_nullSingleton.measure_singleton T₀
    filter_upwards [compl_mem_ae_iff.mpr hsingleton] with s hs
    rcases lt_or_gt_of_ne hs with hslt | hsgt
    · have hT₀_mem : s ∈ Set.Icc (0 : NNReal) T₀ := ⟨bot_le, le_of_lt hslt⟩
      have h_event :
          (fun T : NNReal ↦ Set.indicator (Set.Icc 0 T) w s) =ᶠ[𝓝 T₀] fun _ ↦ w s := by
        filter_upwards [Ioi_mem_nhds hslt] with T hT
        have hs_mem : s ∈ Set.Icc (0 : NNReal) T := ⟨bot_le, le_of_lt hT⟩
        simp [hs_mem]
      -- Proof comment: away from the endpoint `T₀`, the prefix indicator eventually stabilizes.
      have hconst :
          Tendsto (fun _ : NNReal ↦ w s) (𝓝 T₀)
            (𝓝 (Set.indicator (Set.Icc 0 T₀) w s)) := by
        simp [hT₀_mem]
      exact hconst.congr' h_event.symm
    · have hT₀_not_mem : s ∉ Set.Icc (0 : NNReal) T₀ := by
        simp [not_le_of_gt hsgt]
      have h_event :
          (fun T : NNReal ↦ Set.indicator (Set.Icc 0 T) w s) =ᶠ[𝓝 T₀] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hsgt] with T hT
        have hs_not_mem : s ∉ Set.Icc (0 : NNReal) T := by
          have hTs : T < s := hT
          simp [not_le_of_gt hTs]
        simp [hs_not_mem]
      -- Proof comment: if `s` lies strictly to the right of `T₀`, the indicator is eventually
      -- identically zero near `T₀`.
      have hconst :
          Tendsto (fun _ : NNReal ↦ (0 : ℝ)) (𝓝 T₀)
            (𝓝 (Set.indicator (Set.Icc 0 T₀) w s)) := by
        simp [hT₀_not_mem]
      exact hconst.congr' h_event.symm
  -- Proof comment: dominated convergence upgrades the almost-everywhere stabilization of the
  -- interval indicators to continuity of the truncated Stieltjes primitive.
  change Tendsto _ (𝓝 T₀) _
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound hbound_integrable h_lim

/-- The mean-value theorem can be packaged as a square-slope identity on
every nontrivial interval. -/
private lemma exists_sq_deriv_eq_sq_slope
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, (f b - f a) ^ 2 = (deriv f c) ^ 2 * (b - a) ^ 2 := by
  have hdiff : DifferentiableOn ℝ f (Set.Ioo a b) := by
    intro x hx
    exact (hf.differentiable (by norm_num) x).differentiableWithinAt
  rcases exists_deriv_eq_slope f hab hf.continuous.continuousOn hdiff with
    ⟨c, hc, hcDeriv⟩
  refine ⟨c, hc, ?_⟩
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hslope : deriv f c * (b - a) = f b - f a := by
    rw [hcDeriv]
    field_simp [hba_ne]
  -- Proof comment: multiply the mean-value identity by the interval length and square it.
  calc
    (f b - f a) ^ 2 = (deriv f c * (b - a)) ^ 2 := by rw [hslope]
    _ = (deriv f c) ^ 2 * (b - a) ^ 2 := by ring

/-- Every time interval `[a, b]` contains a sample point whose derivative
weight realizes the squared increment of `f ∘ G` on that interval. -/
private lemma exists_timeSample_sqSlope_eq_incrementSq
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (G : ContinuousMap NNReal ℝ)
    {a b : NNReal} (hab : a ≤ b) :
    ∃ u ∈ Set.Icc a b,
      (f (G b) - f (G a)) ^ 2 = (deriv f (G u)) ^ 2 * (G b - G a) ^ 2 := by
  by_cases hEq : G a = G b
  · refine ⟨a, ?_, ?_⟩
    · exact ⟨le_rfl, hab⟩
    · simp [hEq]
  · have hcontOn : ContinuousOn G (Set.Icc a b) := G.continuous.continuousOn
    have hsurj :
        Set.SurjOn G (Set.Icc a b) (Set.uIcc (G a) (G b)) :=
      hcontOn.surjOn_uIcc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rcases lt_or_gt_of_ne hEq with hlt | hgt
    · rcases exists_sq_deriv_eq_sq_slope f hf hlt with ⟨c, hc, hcEq⟩
      have hcMem : c ∈ Set.uIcc (G a) (G b) := by
        simp [Set.uIcc_of_le (le_of_lt hlt), le_of_lt hc.1, le_of_lt hc.2]
      rcases hsurj hcMem with ⟨u, hu, rfl⟩
      exact ⟨u, hu, hcEq⟩
    · rcases exists_sq_deriv_eq_sq_slope f hf hgt with ⟨c, hc, hcEq⟩
      have hcMem : c ∈ Set.uIcc (G a) (G b) := by
        simp [Set.uIcc_of_ge (le_of_lt hgt), le_of_lt hc.1, le_of_lt hc.2]
      rcases hsurj hcMem with ⟨u, hu, huEq⟩
      refine ⟨u, hu, ?_⟩
      -- Proof comment: the reversed-value mean-value identity is orientation-free after squaring.
      rw [huEq]
      calc
        (f (G b) - f (G a)) ^ 2 = (f (G a) - f (G b)) ^ 2 := by ring
        _ = (deriv f c) ^ 2 * (G a - G b) ^ 2 := hcEq
        _ = (deriv f c) ^ 2 * (G b - G a) ^ 2 := by ring

/-- A chosen sample point inside an active dyadic interval stays within
one dyadic mesh width of the left endpoint. -/
private lemma edist_timeSample_dyadicLeft_le_mesh
    (n k : ℕ) (T u : NNReal)
    (hu :
      u ∈ Set.Icc (TimePartition.dyadicPartitionSequence n k)
        (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T))
    (hk : k < partitionBoundIndex TimePartition.dyadicPartitionSequence n T) :
    edist u (TimePartition.dyadicPartitionSequence n k) ≤
      partitionMesh TimePartition.dyadicPartitionSequence n := by
  let P := TimePartition.dyadicPartitionSequence
  have hstrict : StrictMono (P n) :=
    by simpa [P] using TimePartition.dyadicPartitionSequence_isAdmissible.strictMono n
  have hbase :
      P n k ≤ partitionNextPointUpTo P n k T := by
    rw [partitionNextPointUpTo]
    refine le_min ?_ ?_
    · exact le_of_lt (hstrict (Nat.lt_succ_self k))
    · exact le_of_lt ((lt_partitionBoundIndex_iff TimePartition.dyadicPartitionSequence n _ _).mp hk)
  have hdist :
      edist u (P n k) ≤ edist (partitionNextPointUpTo P n k T) (P n k) := by
    have hdistR :
        dist u (P n k) ≤ dist (partitionNextPointUpTo P n k T) (P n k) := by
      have hu1_real : (P n k : ℝ) ≤ u := by
        exact_mod_cast hu.1
      have hbase_real : (P n k : ℝ) ≤ partitionNextPointUpTo P n k T := by
        exact_mod_cast hbase
      rw [NNReal.dist_eq, NNReal.dist_eq, abs_of_nonneg, abs_of_nonneg]
      · exact sub_le_sub_right (by exact_mod_cast hu.2) _
      · exact sub_nonneg.mpr hbase_real
      · exact sub_nonneg.mpr hu1_real
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal hdistR
  -- Proof comment: compare the sampled point to the left endpoint through the enclosing clipped
  -- interval, then appeal to the one-mesh control for the whole interval.
  calc
    edist u (P n k) ≤ edist (partitionNextPointUpTo P n k T) (P n k) := hdist
    _ = edist (P n k) (partitionNextPointUpTo P n k T) := by rw [edist_comm]
    _ ≤ partitionMesh P n := TimePartition.edist_dyadicPoint_clippedNext_le_mesh n k T hk

/-- A nonnegative pointwise coefficient error controls the difference
between the sampled dyadic quadratic sum and the left-endpoint weighted dyadic sum. -/
private lemma abs_sub_sampledWeightDyadicSum_le
    (w : NNReal → ℝ) (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ)
    (ε : ℝ) (u : ℕ → NNReal)
    (hεu :
      ∀ k < partitionBoundIndex TimePartition.dyadicPartitionSequence n T,
        |w (u k) - w (TimePartition.dyadicPartitionSequence n k)| ≤ ε) :
    |Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            w (u k) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2) -
        weightedDyadicSquareVariationSum w G T n| ≤
      ε * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := by
  have hrewrite :
      Finset.sum
            (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
            (fun k ↦
              w (u k) *
                (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                    G (TimePartition.dyadicPartitionSequence n k)) ^ 2) -
          weightedDyadicSquareVariationSum w G T n =
        Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            (w (u k) - w (TimePartition.dyadicPartitionSequence n k)) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2) := by
    -- Proof comment: rewrite the difference of the two dyadic sums as one sum with coefficient
    -- `w (u k) - w (P n k)`.
    rw [weightedDyadicSquareVariationSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    ring
  calc
    |Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            w (u k) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2) -
        weightedDyadicSquareVariationSum w G T n|
        = |Finset.sum
            (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
            (fun k ↦
              (w (u k) - w (TimePartition.dyadicPartitionSequence n k)) *
                (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                    G (TimePartition.dyadicPartitionSequence n k)) ^ 2)| := by
            rw [hrewrite]
    _ ≤ Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            |(w (u k) - w (TimePartition.dyadicPartitionSequence n k)) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2|) := by
      exact
        Finset.abs_sum_le_sum_abs
          (fun k ↦
            (w (u k) - w (TimePartition.dyadicPartitionSequence n k)) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2)
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
    _ = Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            |w (u k) - w (TimePartition.dyadicPartitionSequence n k)| *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hsquare_nonneg :
          0 ≤
            (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                G (TimePartition.dyadicPartitionSequence n k)) ^ 2 := by
        exact
          sq_nonneg
            (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
              G (TimePartition.dyadicPartitionSequence n k))
      rw [abs_mul, abs_of_nonneg hsquare_nonneg]
    _ ≤ Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            ε *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2) := by
      -- Proof comment: bound each coefficient error by the common `ε` and keep the nonnegative
      -- squared increment factor.
      refine Finset.sum_le_sum ?_
      intro k hk
      have hk' : k < partitionBoundIndex TimePartition.dyadicPartitionSequence n T :=
        Finset.mem_range.mp hk
      have hpoint :
          |w (u k) - w (TimePartition.dyadicPartitionSequence n k)| ≤ ε :=
        hεu k hk'
      have hsquare_nonneg :
          0 ≤
            (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                G (TimePartition.dyadicPartitionSequence n k)) ^ 2 := by
        exact
          sq_nonneg
            (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
              G (TimePartition.dyadicPartitionSequence n k))
      simpa using mul_le_mul_of_nonneg_right hpoint hsquare_nonneg
    _ = ε * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := by
      -- Proof comment: factor the constant `ε` out of the dyadic sum and recover the unweighted
      -- quadratic mass.
      rw [weightedDyadicSquareVariationSum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      ring

/-- The dyadic quadratic sums of `f ∘ G` differ from the derivative-
weighted dyadic quadratic sums of `G` by a quantity that tends to `0`. -/
private lemma tendsto_dyadicSquareVariation_comp_minus_weighted_zero
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {VG : NNReal → ℝ} (hVG : HasSquareVariationAlong G VG) :
    ∀ T : NNReal,
      Tendsto
        (fun n ↦
          dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T n -
            weightedDyadicSquareVariationSum (fun s ↦ (deriv f (G s)) ^ 2) G T n)
        atTop
        (nhds 0) := by
  intro T
  let P := TimePartition.dyadicPartitionSequence
  let w : NNReal → ℝ := fun s ↦ (deriv f (G s)) ^ 2
  have hw : Continuous w := continuous_derivSq_comp f hf G
  have hUC :
      UniformContinuousOn w (Set.Icc 0 T) :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : NNReal) T)).uniformContinuousOn_of_continuous
      hw.continuousOn
  let B : ℝ := |VG T| + 1
  have hBpos : 0 < B := by
    dsimp [B]
    linarith [abs_nonneg (VG T)]
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  let η : ℝ := ε / (2 * B)
  have hηpos : 0 < η := by
    dsimp [η]
    positivity
  rcases (Metric.uniformContinuousOn_iff_le.mp hUC) η hηpos with ⟨δ, hδpos, hδclose⟩
  have hmesh :
      ∀ᶠ n in atTop, partitionMesh P n ≤ ENNReal.ofReal δ := by
    rcases
        (ENNReal.tendsto_atTop_zero.mp
          TimePartition.tendsto_partitionMesh_dyadicPartitionSequence)
          (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδpos) with
      ⟨N, hN⟩
    exact Filter.eventually_atTop.2 ⟨N, hN⟩
  rcases Filter.eventually_atTop.1 hmesh with ⟨N₁, hN₁⟩
  rcases Filter.eventually_atTop.1
      (eventually_le_weightedDyadicSquareVariationSum_one_abs_add_one hVG T) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hnmesh : partitionMesh P n ≤ ENNReal.ofReal δ := hN₁ n (le_of_max_le_left hn)
  have hnmass :
      weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n ≤ B :=
    hN₂ n (le_of_max_le_right hn)
  let N := partitionBoundIndex P n T
  have hleft :
      ∀ k < N, P n k ≤ partitionNextPointUpTo P n k T := by
    intro k hk
    rw [partitionNextPointUpTo]
    refine le_min ?_ ?_
    · exact le_of_lt ((TimePartition.dyadicPartitionSequence_isAdmissible.strictMono n)
        (Nat.lt_succ_self k))
    · exact le_of_lt ((lt_partitionBoundIndex_iff TimePartition.dyadicPartitionSequence n _ _).mp hk)
  have hsamples :
      ∀ k < N,
        ∃ u ∈ Set.Icc (P n k) (partitionNextPointUpTo P n k T),
          (f (G (partitionNextPointUpTo P n k T)) - f (G (P n k))) ^ 2 =
            (deriv f (G u)) ^ 2 * (G (partitionNextPointUpTo P n k T) - G (P n k)) ^ 2 := by
    intro k hk
    exact exists_timeSample_sqSlope_eq_incrementSq f hf G (a := P n k)
      (b := partitionNextPointUpTo P n k T) (hleft k hk)
  classical
  choose u hu_mem hu_eq using hsamples
  let sample : ℕ → NNReal := fun k ↦ if hk : k < N then u k hk else 0
  have hsample_mem :
      ∀ k < N, sample k ∈ Set.Icc (P n k) (partitionNextPointUpTo P n k T) := by
    intro k hk
    simpa [sample, hk] using hu_mem k hk
  have hactual :
      dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T n =
        Finset.sum (Finset.range N) (fun k ↦
          w (sample k) * (G (partitionNextPointUpTo P n k T) - G (P n k)) ^ 2) := by
    -- Proof comment: choose one mean-value sample on each active interval and rewrite every
    -- quadratic increment of `f ∘ G` through that sampled derivative weight.
    rw [dyadic_p_variation_sum, partitionPVariationSum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    simpa [w, sample, hk', sq_abs] using hu_eq k hk'
  have hcoeff :
      ∀ k < N, |w (sample k) - w (P n k)| ≤ η := by
    intro k hk
    have hleft_mem : P n k ∈ Set.Icc (0 : NNReal) T :=
      TimePartition.dyadicPoint_mem_Icc_of_lt_boundIndex n k T hk
    have hsample_memT : sample k ∈ Set.Icc (0 : NNReal) T := by
      have hsamp := hsample_mem k hk
      constructor
      · exact bot_le
      · exact le_trans hsamp.2 (by
          rw [partitionNextPointUpTo]
          exact min_le_right _ _)
    have hsample_dist :
        dist (sample k) (P n k) ≤ δ := by
      have hedist :
          edist (sample k) (P n k) ≤ partitionMesh P n := by
        simpa [P] using edist_timeSample_dyadicLeft_le_mesh n k T (sample k)
          (hsample_mem k hk) hk
      have hedist' :
          edist (sample k) (P n k) ≤ ENNReal.ofReal δ :=
        le_trans hedist hnmesh
      exact
        (ENNReal.ofReal_le_ofReal_iff hδpos.le).mp
          (by simpa [edist_dist] using hedist')
    have hclose :
        dist (w (sample k)) (w (P n k)) ≤ η :=
      hδclose (sample k) hsample_memT (P n k) hleft_mem hsample_dist
    simpa [Real.dist_eq] using hclose
  have hmainBound :
      |dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T n -
          weightedDyadicSquareVariationSum w G T n| ≤
        η * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := by
    -- Proof comment: the sampled-slope representation turns the chain-rule error into a pure
    -- coefficient error, which is controlled by uniform continuity of the derivative weight.
    rw [hactual]
    exact abs_sub_sampledWeightDyadicSum_le w G T n η sample hcoeff
  have hbound :
      |dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T n -
          weightedDyadicSquareVariationSum w G T n| ≤
        η * B := by
    exact le_trans hmainBound (mul_le_mul_of_nonneg_left hnmass (le_of_lt hηpos))
  have hηB :
      η * B = ε / 2 := by
    have hB_ne : B ≠ 0 := ne_of_gt hBpos
    calc
      η * B = (ε / (2 * B)) * B := by rfl
      _ = ε / 2 := by
            field_simp [hB_ne]
  have hfinal :
      |dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T n -
          weightedDyadicSquareVariationSum w G T n| < ε := by
    have hhalf : ε / 2 < ε := by linarith
    exact lt_of_le_of_lt (by simpa [B, η, w, hηB] using hbound) hhalf
  simpa [Real.dist_eq, w] using hfinal

/-- For a continuous dyadic square-variation witness `VG` of `G` and a `C¹` function `f`,
the closed-prefix integral of `(deriv f (G s)) ^ 2` against the canonical Stieltjes measure
of `VG` defines a continuous dyadic square-variation witness of `f ∘ G`. -/
theorem exists_squareVariation_comp_eq_lebesgueStieltjesIntegral
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hVG : HasSquareVariationAlong G VG) :
    ∃ VfG : ContinuousMap NNReal ℝ,
      HasSquareVariationAlong ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) VfG ∧
        ∀ T : NNReal,
          VfG T =
            ∫ s in Set.Icc 0 T, (deriv f (G s)) ^ 2
              ∂(squareVariationStieltjesMeasure hVG) := by
  have hmonoVG : Monotone VG := (HasSquareVariationAlong.zero_and_monotone hVG).2
  let μVG : Measure NNReal := squareVariationStieltjesMeasure hVG
  let VfG : ContinuousMap NNReal ℝ :=
    { toFun := fun T ↦ ∫ s in Set.Icc 0 T, (deriv f (G s)) ^ 2 ∂μVG
      continuous_toFun := by
        simpa only [μVG, squareVariationStieltjesMeasure] using
          continuous_stieltjesIntegral_derivSq_comp f hf G VG hmonoVG }
  refine ⟨VfG, ?_⟩
  refine ⟨?_, ?_⟩
  · intro T
    have hzero :
        Tendsto
          (fun n ↦
            dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T n -
              weightedDyadicSquareVariationSum (fun s ↦ (deriv f (G s)) ^ 2) G T n)
          atTop
          (nhds 0) :=
      tendsto_dyadicSquareVariation_comp_minus_weighted_zero (G := G) (VG := VG) f hf hVG T
    have hweighted :
        Tendsto
          (fun n ↦
            weightedDyadicSquareVariationSum (fun s ↦ (deriv f (G s)) ^ 2) G T n)
          atTop
          (nhds (∫ s in Set.Icc 0 T, (deriv f (G s)) ^ 2 ∂μVG)) :=
      tendsto_weightedDyadicSquareVariationSum_of_continuous
          (G := G) (VG := VG) (fun s ↦ (deriv f (G s)) ^ 2)
          (continuous_derivSq_comp f hf G) hVG T
    have hsum :
        Tendsto
          (fun n ↦
            (dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T n -
                weightedDyadicSquareVariationSum (fun s ↦ (deriv f (G s)) ^ 2) G T n) +
              weightedDyadicSquareVariationSum (fun s ↦ (deriv f (G s)) ^ 2) G T n)
          atTop
          (nhds (0 + ∫ s in Set.Icc 0 T, (deriv f (G s)) ^ 2 ∂μVG)) :=
      hzero.add hweighted
    have hrewrite :
        (fun n ↦
          (dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T n -
              weightedDyadicSquareVariationSum (fun s ↦ (deriv f (G s)) ^ 2) G T n) +
            weightedDyadicSquareVariationSum (fun s ↦ (deriv f (G s)) ^ 2) G T n) =
          dyadic_p_variation_sum 2 ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) T := by
      funext n
      ring
    -- Proof comment: the actual dyadic sums are the sum of the vanishing comparison error and
    -- the derivative-weighted sums, so the two convergence statements assemble directly.
    rw [hrewrite] at hsum
    simpa [VfG, μVG] using hsum
  · intro T
    rfl

/-- If `f ∈ C¹(ℝ)` and `VG`, `VfG` are chosen continuous square-variation
paths for `G` and `f ∘ G`, then in the Lebesgue--Stieltjes sense
`VfG T = ∫ s in Set.Icc 0 T, (deriv f (G s))^2 ∂(squareVariationStieltjesMeasure hVG)`. -/
theorem squareVariation_comp_eq_lebesgueStieltjesIntegral_of_realizations
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hVG : HasSquareVariationAlong G VG)
    {VfG : ContinuousMap NNReal ℝ}
    (hVfG : HasSquareVariationAlong ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) VfG) :
    ∀ T : NNReal,
      VfG T =
        ∫ s in Set.Icc 0 T, (deriv f (G s)) ^ 2 ∂(squareVariationStieltjesMeasure hVG) := by
  intro T
  rcases exists_squareVariation_comp_eq_lebesgueStieltjesIntegral
      (G := G) (VG := VG) f hf hVG with ⟨VfG', hVfG', hVfG'_formula⟩
  have hEq : (VfG : NNReal → ℝ) = VfG' := HasSquareVariationAlong.unique hVfG hVfG'
  exact (congrFun hEq T).trans (hVfG'_formula T)

/-- If `f ∈ C¹(ℝ)` and `G` has continuous square variation along the
dyadic partitions, then the composed path `t ↦ f (G t)` again has continuous square variation. -/
theorem hasContinuousSquareVariation_comp
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hG : HasContinuousSquareVariation G) :
    HasContinuousSquareVariation ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) := by
  rcases hG with ⟨VG, hVG⟩
  -- Proof comment: the universal witness theorem already returns a continuous square-variation path
  -- of `f ∘ G`; the owner-level statement keeps only that path and its convergence property.
  rcases exists_squareVariation_comp_eq_lebesgueStieltjesIntegral f hf hVG with ⟨VfG, hVfG, -⟩
  exact ⟨VfG, hVfG⟩

/-- The set `𝒞_qv` of continuous paths with continuous dyadic square variation is closed
under composition with a `C¹` real function. -/
theorem mem_𝒞_qv_comp
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hG : G ∈ 𝒞_qv) :
    ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G) ∈ 𝒞_qv := by
  simpa [mem_𝒞_qv_iff] using
    hasContinuousSquareVariation_comp f hf ((mem_𝒞_qv_iff G).1 hG)

/-- If `f` is `C¹` and `G` belongs to `𝒞_qv`, the dyadic bracket of `f ∘ G` at `T` is the
integral of `(deriv f (G s)) ^ 2` over `[0, T]` against the Stieltjes measure of the
dyadic bracket of `G`. -/
theorem squareVariation_comp_eq_lebesgueStieltjesIntegral
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hG : G ∈ 𝒞_qv) :
    ∀ T : NNReal,
      continuousSquareVariationBracket
          ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G)
          (mem_𝒞_qv_comp f hf hG) T =
        ∫ s in Set.Icc 0 T, (deriv f (G s)) ^ 2
          ∂(continuousSquareVariationMeasure G hG) := by
  intro T
  -- Proof comment: specialize the realization theorem to the canonical brackets of `G` and
  -- `f ∘ G`.
  simpa [continuousSquareVariationMeasure] using
    squareVariation_comp_eq_lebesgueStieltjesIntegral_of_realizations
      (G := G)
      (VG := continuousSquareVariationBracket G hG)
      (VfG := continuousSquareVariationBracket
        ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G)
        (mem_𝒞_qv_comp f hf hG))
      f hf
      (continuousSquareVariationBracket_spec G hG)
      (continuousSquareVariationBracket_spec
        ((⟨f, hf.continuous⟩ : C(ℝ, ℝ)).comp G)
        (mem_𝒞_qv_comp f hf hG))
      T

end
