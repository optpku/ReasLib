/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import ReasLib.MeasureTheory.Measure.Tight
public import ReasLib.Probability.Distributions.Uniform
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tightness of real probability laws

A uniform bound on the first absolute moment gives a uniform tail estimate
outside centered compact intervals and hence tightness. Markov's inequality
gives the first-moment estimate, and Chebyshev's inequality gives a quadratic
tail bound for the laws of centered variables of variance one.

The module also proves failure of tightness for Dirac masses at the natural
numbers and for uniform laws on centered intervals of growing radius.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 13 and 15.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

open ProbabilityTheory (uniformSymmetricInterval uniformSymmetricInterval_apply_Icc_of_le)

universe v

/-- Every compact subset of `ℝ` is contained in a centered closed interval of positive radius. -/
private lemma exists_pos_subset_centeredIcc {K : Set ℝ} (hK : IsCompact K) :
    ∃ R > 0, K ⊆ Set.Icc (-R) R := by
  -- Compact sets in `ℝ` are bounded, so a single norm bound controls both sides.
  obtain ⟨R, hRpos, hRbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R, hRpos, ?_⟩
  intro x hx
  have hxabs : |x| ≤ R := by
    simpa [Real.norm_eq_abs] using hRbound x hx
  exact abs_le.mp hxabs

/-- For a nonnegative radius `R`, the complement of `[-R,R]` is the strict norm tail
`{x | R < ‖x‖}`. -/
private lemma compl_centeredIcc_eq_norm_gt {R : ℝ} (_hR : 0 ≤ R) :
    (Set.Icc (-R) R : Set ℝ)ᶜ = {x : ℝ | R < ‖x‖} := by
  ext x
  constructor
  · intro hx
    have hxIcc : x ∉ Set.Icc (-R) R := hx
    have hnot : ¬ |x| ≤ R := by
      intro hxabs
      exact hxIcc (abs_le.mp hxabs)
    exact by
      simpa [Real.norm_eq_abs] using lt_of_not_ge hnot
  · intro hx
    have hxnorm : R < |x| := by
      simpa [Real.norm_eq_abs] using hx
    have hxIcc : x ∉ Set.Icc (-R) R := by
      intro hxmem
      exact not_lt_of_ge (abs_le.mpr hxmem) hxnorm
    exact hxIcc

/-- If a real probability law has first absolute moment bounded by a finite `C`, the mass outside
the centered interval of radius `(C.toReal + 1) / ε` is strictly less than `ENNReal.ofReal ε`
for every positive real `ε`. -/
theorem measure_centeredIcc_compl_lt_of_lintegral_abs_le
    (ν : ProbabilityMeasure ℝ) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbound : ∫⁻ x, ENNReal.ofReal |x| ∂(ν : Measure ℝ) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    (ν : Measure ℝ) (Set.Icc (-((C.toReal + 1) / ε)) ((C.toReal + 1) / ε))ᶜ <
      ENNReal.ofReal ε := by
  let R : ℝ := (C.toReal + 1) / ε
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hRnonzero : ENNReal.ofReal R ≠ 0 := by
    exact (ENNReal.ofReal_ne_zero_iff).2 hRpos
  have hmeas :
      AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal |x|) (ν : Measure ℝ) := by
    -- The absolute-value control function is measurable.
    exact (ENNReal.measurable_ofReal.comp continuous_abs.measurable).aemeasurable
  have hmarkov :
      (ν : Measure ℝ) {x : ℝ | ENNReal.ofReal R ≤ ENNReal.ofReal |x|} ≤
        (∫⁻ x, ENNReal.ofReal |x| ∂(ν : Measure ℝ)) / ENNReal.ofReal R :=
    MeasureTheory.meas_ge_le_lintegral_div hmeas hRnonzero ENNReal.ofReal_ne_top
  have hcompl_le :
      (ν : Measure ℝ) (Set.Icc (-R) R)ᶜ ≤
        (ν : Measure ℝ) {x : ℝ | ENNReal.ofReal R ≤ ENNReal.ofReal |x|} := by
    refine measure_mono ?_
    intro x hx
    have hxnorm : R < ‖x‖ := by
      rw [compl_centeredIcc_eq_norm_gt hRpos.le] at hx
      exact hx
    change ENNReal.ofReal R ≤ ENNReal.ofReal |x|
    have hxle : R ≤ |x| := by
      simpa [Real.norm_eq_abs] using hxnorm.le
    exact ENNReal.ofReal_le_ofReal hxle
  have hbound' :
      ∫⁻ x, ENNReal.ofReal |x| ∂(ν : Measure ℝ) ≤ ENNReal.ofReal C.toReal := by
    simpa [ENNReal.ofReal_toReal hC.ne] using hbound
  have hdiv_lt :
      (∫⁻ x, ENNReal.ofReal |x| ∂(ν : Measure ℝ)) / ENNReal.ofReal R <
        ENNReal.ofReal ε := by
    have hstep :
        (∫⁻ x, ENNReal.ofReal |x| ∂(ν : Measure ℝ)) / ENNReal.ofReal R ≤
          ENNReal.ofReal C.toReal / ENNReal.ofReal R :=
      ENNReal.div_le_div_right hbound' _
    have hratio_lt : C.toReal / R < ε := by
      dsimp [R]
      have hεne : ε ≠ 0 := by linarith
      rw [div_lt_iff₀ hRpos]
      have hmul : ε * ((C.toReal + 1) / ε) = C.toReal + 1 := by
        field_simp [hεne]
      rw [hmul]
      linarith
    calc
      (∫⁻ x, ENNReal.ofReal |x| ∂(ν : Measure ℝ)) / ENNReal.ofReal R
          ≤ ENNReal.ofReal C.toReal / ENNReal.ofReal R := hstep
      _ = ENNReal.ofReal (C.toReal / R) := by
        rw [ENNReal.ofReal_div_of_pos hRpos]
      _ < ENNReal.ofReal ε := by
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hratio_lt
  -- Combine the interval-complement inclusion with Markov's inequality.
  have hfinal := lt_of_le_of_lt (le_trans hcompl_le hmarkov) hdiv_lt
  simpa [R] using hfinal

-- Proof sketch: use the canonical tightness criterion on `ℝ` together with Markov's inequality for
-- the nonnegative function `x ↦ ENNReal.ofReal |x|`, obtaining a uniform tail bound from the
-- finite extended first-moment bound.
/-- A family of laws on `ℝ` with uniformly bounded first absolute
moment, expressed as a finite extended nonnegative expectation, is tight. -/
theorem isTightMeasureSet_of_lintegral_abs_le {I : Type v}
    (μ : I → ProbabilityMeasure ℝ) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbound : ∀ i, ∫⁻ x, ENNReal.ofReal |x| ∂(μ i : Measure ℝ) ≤ C) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' Set.range μ) := by
  have himage :
      ProbabilityMeasure.toMeasure '' Set.range μ =
        FiniteMeasure.toMeasure '' Set.range (fun i ↦ (μ i).toFiniteMeasure) := by
    ext ν
    constructor
    · rintro ⟨σ, ⟨i, rfl⟩, rfl⟩
      exact ⟨(μ i).toFiniteMeasure, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨σ, ⟨i, rfl⟩, hσ⟩
      exact ⟨μ i, ⟨i, rfl⟩, hσ⟩
  rw [himage]
  refine (MeasureTheory.FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt
    (Set.range fun i ↦ (μ i).toFiniteMeasure)).2 ?_
  intro ε hε
  let R : ℝ := (C.toReal + 1) / ε
  refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
  intro ν hν
  rcases Set.mem_range.mp hν with ⟨i, rfl⟩
  -- Markov's inequality gives the required uniform escape bound.
  simpa [R] using
    measure_centeredIcc_compl_lt_of_lintegral_abs_le (μ i) hC (hbound i) hε

-- Proof sketch: for any compact set `K ⊆ ℝ`, choose `n` outside a bounded interval containing
-- `K`; then the Dirac mass at `n` gives mass `1` to `Kᶜ`.
/-- The family `(δₙ)ₙ` of Dirac probability measures on `ℝ` is not
tight. -/
theorem not_isTightMeasureSet_diracProba_nat :
    ¬ IsTightMeasureSet
      (ProbabilityMeasure.toMeasure '' Set.range (fun n : ℕ ↦ diracProba (n : ℝ))) := by
  intro htight
  have hhalf : 0 < (1 / 2 : ℝ≥0∞) := ENNReal.half_pos one_ne_zero
  obtain ⟨K, hKcompact, hKcompl⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) (1 / 2) hhalf
  obtain ⟨R, _, hKsubset⟩ := exists_pos_subset_centeredIcc hKcompact
  let n : ℕ := Nat.ceil R + 1
  have hn_gt : R < (n : ℝ) := by
    have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have hsucc : (Nat.ceil R : ℝ) < (Nat.ceil R : ℝ) + 1 := by
      exact lt_add_one _
    exact by
      simpa [n] using lt_of_le_of_lt hceil hsucc
  have hn_not_mem_Icc : (n : ℝ) ∉ Set.Icc (-R) R := by
    intro hnmem
    exact not_lt_of_ge hnmem.2 hn_gt
  have hn_not_mem_K : (n : ℝ) ∉ K := by
    intro hmem
    exact hn_not_mem_Icc (hKsubset hmem)
  have hdirac_le :
      ((diracProba (n : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) Kᶜ ≤ 1 / 2 := by
    exact hKcompl _ ⟨diracProba (n : ℝ), ⟨n, rfl⟩, rfl⟩
  have hdirac_eq :
      ((diracProba (n : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) Kᶜ = 1 := by
    exact diracProba_toMeasure_apply_of_mem (A := Kᶜ) hn_not_mem_K
  rw [hdirac_eq] at hdirac_le
  exact (not_le_of_gt (by simpa only [one_div] using ENNReal.one_half_lt_one)) hdirac_le

-- Proof sketch: any compact set is contained in some bounded interval, and for sufficiently large
-- `n` the normalized Lebesgue mass of that compact set inside `[-n,n]` stays strictly below `1`.
/-- The family of uniform laws on `[-n,n]`, indexed by natural radii and including the Dirac law
at radius zero, is not tight. -/
theorem not_isTightMeasureSet_uniformSymmetricInterval :
    ¬ IsTightMeasureSet (ProbabilityMeasure.toMeasure '' Set.range uniformSymmetricInterval) := by
  intro htight
  have hhalf : 0 < (1 / 2 : ℝ≥0∞) := ENNReal.half_pos one_ne_zero
  obtain ⟨K, hKcompact, hKcompl⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) (1 / 2) hhalf
  obtain ⟨R, hRpos, hKsubset⟩ := exists_pos_subset_centeredIcc hKcompact
  let n : ℕ := max 1 (Nat.ceil (2 * R) + 1)
  have hn_nonzero : n ≠ 0 := by
    have h1 : 1 ≤ n := by
      dsimp [n]
      exact le_max_left 1 (Nat.ceil (2 * R) + 1)
    exact Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one h1)
  have htwoR_lt : 2 * R < (n : ℝ) := by
    have hceil : 2 * R ≤ (Nat.ceil (2 * R) : ℝ) := Nat.le_ceil (2 * R)
    have hsucc : (Nat.ceil (2 * R) : ℝ) < ((Nat.ceil (2 * R) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil (2 * R))
    have haux : 2 * R < ((Nat.ceil (2 * R) + 1 : ℕ) : ℝ) := by
      exact lt_of_le_of_lt hceil hsucc
    have hmax : ((Nat.ceil (2 * R) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      dsimp [n]
      exact_mod_cast le_max_right 1 (Nat.ceil (2 * R) + 1)
    exact lt_of_lt_of_le haux hmax
  have hRle : R ≤ (n : ℝ) := by
    linarith
  have hratio_lt_half : R / (n : ℝ) < 1 / 2 := by
    have hnreal_pos : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn_nonzero
    rw [div_lt_iff₀ hnreal_pos]
    linarith
  have hinterval_compl_gt :
      (1 / 2 : ℝ≥0∞) <
        (uniformSymmetricInterval n : Measure ℝ) (Set.Icc (-R) R)ᶜ := by
    have hnreal_pos : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn_nonzero
    have hright_pos : 0 < 1 - R / (n : ℝ) := by
      linarith
    have hhalf_lt_real : (1 / 2 : ℝ) < 1 - R / (n : ℝ) := by
      linarith
    have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 2 by norm_num)]
      norm_num
    have hhalf_lt_enn :
        ENNReal.ofReal (1 / 2 : ℝ) < ENNReal.ofReal (1 - R / (n : ℝ)) := by
      exact (ENNReal.ofReal_lt_ofReal_iff hright_pos).2 hhalf_lt_real
    calc
      (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := hhalf_eq
      _ < ENNReal.ofReal (1 - R / (n : ℝ)) := hhalf_lt_enn
      _ = (uniformSymmetricInterval n : Measure ℝ) (Set.Icc (-R) R)ᶜ := by
        rw [MeasureTheory.prob_compl_eq_one_sub measurableSet_Icc]
        rw [uniformSymmetricInterval_apply_Icc_of_le hn_nonzero hRpos.le hRle]
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) by norm_num]
        rw [← ENNReal.ofReal_sub 1 (div_nonneg hRpos.le hnreal_pos.le)]
  have hsubset_compl : (Set.Icc (-R) R : Set ℝ)ᶜ ⊆ Kᶜ := by
    intro x hx hxK
    exact hx (hKsubset hxK)
  have hKcompl_gt :
      (1 / 2 : ℝ≥0∞) < (uniformSymmetricInterval n : Measure ℝ) Kᶜ := by
    exact lt_of_lt_of_le hinterval_compl_gt (measure_mono hsubset_compl)
  have hKcompl_le_n :
      (uniformSymmetricInterval n : Measure ℝ) Kᶜ ≤ 1 / 2 := by
    exact hKcompl _ ⟨uniformSymmetricInterval n, ⟨n, rfl⟩, rfl⟩
  exact not_lt_of_ge hKcompl_le_n hKcompl_gt

end MeasureTheory

namespace ProbabilityTheory

open Filter MeasureTheory
open scoped Topology

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For a sequence of almost everywhere measurable, centered real random variables of variance
one, Chebyshev's inequality bounds the mass of each law on the strict norm tail of positive
radius `K` by `1 / K ^ 2`. -/
theorem measure_map_norm_gt_le_inv_sq_of_variance_one
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_aemeasurable : ∀ n, AEMeasurable (X n) P)
    (hX_mean : ∀ n, P[X n] = 0)
    (hX_var : ∀ n, Var[X n; P] = 1)
    (n : ℕ) {K : ℝ} (hK : 0 < K) :
    (ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX_aemeasurable n) : Measure ℝ)
        {x | K < ‖x‖} ≤ ENNReal.ofReal (1 / K ^ 2) := by
  -- Rewrite the norm tail as its preimage under the random variable.
  change (Measure.map (X n) P) {x | K < ‖x‖} ≤ ENNReal.ofReal (1 / K ^ 2)
  rw [Measure.map_apply_of_aemeasurable (hX_aemeasurable n)
    (measurableSet_lt measurable_const measurable_norm)]
  -- The variance is nonzero, so the random variable lies in L².
  have h_memLp : MemLp (X n) 2 P := by
    refine memLp_two_of_variance_ne_zero (hX_aemeasurable n).aestronglyMeasurable ?_
    simp [hX_var n]
  -- The strict tail is contained in the closed Chebyshev event.
  have h_event :
      P {ω | K < ‖X n ω‖} ≤ P {ω | K ≤ |X n ω - P[X n]|} := by
    refine measure_mono ?_
    intro ω hω
    simpa [Real.norm_eq_abs, hX_mean n] using le_of_lt (show K < ‖X n ω‖ from hω)
  exact h_event.trans <| by
    simpa [hX_var n] using meas_ge_le_variance_div_sq h_memLp hK

/-- For a sequence of almost everywhere measurable, centered real random variables of variance
one, the supremum of the strict norm-tail masses over the range of laws is at most `1 / K ^ 2`
for every positive radius `K`. -/
theorem iSup_measure_map_norm_gt_le_inv_sq_of_variance_one
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_aemeasurable : ∀ n, AEMeasurable (X n) P)
    (hX_mean : ∀ n, P[X n] = 0)
    (hX_var : ∀ n, Var[X n; P] = 1)
    {K : ℝ} (hK : 0 < K) :
    (⨆ μ ∈ Set.range (fun n ↦
      (ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX_aemeasurable n) : Measure ℝ)),
      μ {x | K < ‖x‖}) ≤ ENNReal.ofReal (1 / K ^ 2) := by
  -- Evaluate the supremum on a representative law from the range.
  refine iSup₂_le fun μ hμ ↦ ?_
  rcases hμ with ⟨n, rfl⟩
  exact measure_map_norm_gt_le_inv_sq_of_variance_one P X hX_aemeasurable hX_mean hX_var n hK

/-- The laws of a sequence of almost everywhere measurable, centered real random variables
of variance one form a tight set of measures. -/
theorem isTightMeasureSet_range_map_of_variance_one
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_aemeasurable : ∀ n, AEMeasurable (X n) P)
    (hX_mean : ∀ n, P[X n] = 0)
    (hX_var : ∀ n, Var[X n; P] = 1) :
    IsTightMeasureSet
      (Set.range fun n ↦
        (ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩ (hX_aemeasurable n) : Measure ℝ)) := by
  -- Reduce convergence of the quadratic bound to the real-variable limit.
  have h_invSq_real : Tendsto (fun K : ℝ ↦ 1 / K ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [pow_zero] using
      (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (p := 0) (q := 2) (by decide))
  have h_invSq_tendsto : Tendsto (fun K : ℝ ↦ ENNReal.ofReal (1 / K ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h_invSq_real
  -- Squeeze the tail supremum between zero and the uniform Chebyshev bound.
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_invSq_tendsto (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  exact iSup_measure_map_norm_gt_le_inv_sq_of_variance_one P X hX_aemeasurable hX_mean hX_var hK

end ProbabilityTheory
