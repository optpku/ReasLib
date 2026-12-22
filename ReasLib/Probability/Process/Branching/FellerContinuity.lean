/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Branching.FellerMoments
public import ReasLib.Probability.Process.KolmogorovChentsov.Global
public import ReasLib.Probability.Process.PathRegularity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous versions of Feller branching diffusions

The fourth moment of an increment admits a bound proportional to the squared
time difference on each finite horizon. The Kolmogorov continuity criterion
then gives a nonnegative modification with almost surely continuous paths
under a fixed initial law. For a Markov realization of the Feller branching
kernels, the initial coordinate selects a single version that has this
property under each starting law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

universe u

namespace ProbabilityTheory

/-- A real-valued process on nonnegative time satisfying the Kolmogorov criterion
on every bounded interval with exponents `4` and `1` has an almost surely continuous
modification, using the admissible Hölder exponent `1 / 8`. -/
private lemma existsContinuousRealModificationOfKolmogorov
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : NNReal → Ω → ℝ}
    (hbound :
      ∀ T : NNReal, ∃ C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T (4 : ℝ≥0) (1 : ℝ≥0) C) :
    ∃ Xc : NNReal → Ω → ℝ,
      AreModifications μ X Xc ∧
        HasAlmostSurelyContinuousPaths μ Xc := by
  let γ : ℝ≥0 := (1 : ℝ≥0) / 8
  have hγpos : 0 < γ := by
    norm_num [γ]
  have hγlt : (γ : ℝ) < (1 : ℝ) / 4 := by
    norm_num [γ]
  have hγle : γ ≤ 1 := by
    have h8 : (1 : ℝ≥0) ≤ 8 := by norm_num
    have h : ((1 : ℝ≥0) / 8 : ℝ≥0) ≤ 1 := by
      exact div_le_self (by positivity : 0 ≤ (1 : ℝ≥0)) h8
    change ((1 : ℝ≥0) / 8 : ℝ≥0) ≤ 1
    exact h
  have hkolm :
      ∀ T : NNReal, ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C := by
    intro T
    rcases hbound T with ⟨C, hC⟩
    exact ⟨(4 : ℝ≥0), (1 : ℝ≥0), C, hC⟩
  rcases exists_modification_with_locally_holder_paths (μ := μ) (X := X) hkolm with
    ⟨Xc, hmod, hholder, -⟩
  refine ⟨Xc, hmod, ?_⟩
  let γIoc : Set.Ioc (0 : ℝ≥0) (1 : ℝ≥0) := ⟨γ, ⟨hγpos, hγle⟩⟩
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  -- Local Hölder regularity at exponent `1 / 8` implies continuity.
  exact
    continuous_of_locallyHolderWith (γ := γIoc) <| by
      simpa [γIoc, γ] using! hholder γ hγpos
        (fun T ↦ by
          rcases hbound T with ⟨C, hC⟩
          refine ⟨(4 : ℝ≥0), (1 : ℝ≥0), C, hC, ?_⟩
          simpa using hγlt)
        ω

/-- Applying `Real.toNNReal` to a continuous real-valued modification of the
real coercion of an `NNReal`-valued process gives a continuous modification in `NNReal`. -/
private lemma continuousNnrealVersionOfRealModification
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ynn : NNReal → Ω → NNReal} {Yr YrC : NNReal → Ω → ℝ}
    (hmod : AreModifications μ Yr YrC)
    (hYr : ∀ t ω, Yr t ω = (Ynn t ω : ℝ))
    (hcont : HasAlmostSurelyContinuousPaths μ YrC) :
    ∃ Yc : NNReal → Ω → NNReal,
      AreModifications μ Ynn Yc ∧
        HasAlmostSurelyContinuousPaths μ Yc := by
  let Yc : NNReal → Ω → NNReal := fun t ω ↦ Real.toNNReal (YrC t ω)
  refine ⟨Yc, ?_, ?_⟩
  · intro t
    filter_upwards [hmod t] with ω hω
    -- Proof comment: the original process is nonnegative because it already lands in `NNReal`,
    -- so `Real.toNNReal` collapses the transported real equality back to the original value.
    change Ynn t ω = Real.toNNReal (YrC t ω)
    rw [← hω, hYr t ω]
    exact (Real.toNNReal_coe : Real.toNNReal ((Ynn t ω : NNReal) : ℝ) = Ynn t ω).symm
  · filter_upwards [hcont] with ω hω
    -- Proof comment: composing a continuous real path with `Real.toNNReal` preserves continuity.
    simpa [HasAlmostSurelyContinuousPaths, processPath, Yc] using!
      continuous_real_toNNReal.comp hω

/-- The product of the Dirac law at `x` and the starting law `P x` records the
deterministic initial state in the first coordinate and the sample in the second. -/
private def branchingDiffusionProductStartMeasure
    {Ω : Type u} [MeasurableSpace Ω]
    (P : NNReal → ProbabilityMeasure Ω) (x : NNReal) :
    ProbabilityMeasure (NNReal × Ω) :=
  ⟨(Measure.dirac x).prod (P x : Measure Ω), inferInstance⟩

/-- The product-start law is the pushforward of `P x` by the embedding
`ω ↦ (x, ω)`. -/
private lemma branchingDiffusionProductStartMeasure_eq_map_fixedStart
    {Ω : Type u} [MeasurableSpace Ω]
    (P : NNReal → ProbabilityMeasure Ω) (x : NNReal) :
    (branchingDiffusionProductStartMeasure P x : Measure (NNReal × Ω)) =
      (P x : Measure Ω).map (fun ω ↦ (x, ω)) := by
  -- Proof comment: `Measure.dirac_prod` identifies the deterministic first coordinate with the
  -- fixed-start embedding.
  change ((Measure.dirac x).prod (P x : Measure Ω)) = (P x : Measure Ω).map (fun ω ↦ (x, ω))
  rw [Measure.dirac_prod]

/-- Evaluating the product-space process along `ω ↦ (x, ω)` recovers the
original time-`t` coordinate `Y t`. -/
private lemma branchingDiffusionProductStartProcess_comp_fixedStart
    {Ω : Type u} [MeasurableSpace Ω]
    {Y : NNReal → Ω → NNReal} (x t : NNReal) :
    (fun s : NNReal × Ω ↦ Y t s.2) ∘ (fun ω ↦ (x, ω)) = Y t := by
  -- Proof comment: evaluating at a fixed first coordinate simply projects to the original sample.
  funext ω
  rfl

/-- The fourth power of the extended distance between two reals is the
`ENNReal.ofReal` image of the fourth power of their difference. -/
private lemma realEdist_pow_four_eq_ofReal_sub_pow_four (a b : ℝ) :
    edist a b ^ (4 : ℝ) = ENNReal.ofReal ((b - a) ^ 4) := by
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast]
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg (a - b))]
  congr 1
  have habs : |a - b| ^ 4 = (a - b) ^ 4 := by
    rw [show |a - b| ^ 4 = (|a - b| ^ 2) ^ 2 by ring,
      show (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 by ring, sq_abs]
  calc
    |a - b| ^ 4 = (a - b) ^ 4 := habs
    _ = (b - a) ^ 4 := by ring_nf

/-- For ordered times in `Set.Icc (0,T)`, the squared extended distance is
the `ENNReal.ofReal` image of the squared real time gap. -/
private lemma subtypeIccEdistPowTwoEqOfLe
    {T : NNReal} {s t : Set.Icc (0 : NNReal) T} (hst : s.1 ≤ t.1) :
    edist s t ^ (2 : ℝ) = ENNReal.ofReal (((t.1 : ℝ) - s.1) ^ 2) := by
  -- Proof comment: on an ordered interval pair, the subtype distance is just the ambient real
  -- difference `t - s`, so squaring it removes the remaining metric wrapper.
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
  rw [edist_dist, Subtype.dist_eq, NNReal.dist_eq]
  have hst_real : (s.1 : ℝ) ≤ t.1 := by
    exact_mod_cast hst
  have hgap_nonneg : 0 ≤ (t.1 : ℝ) - s.1 := sub_nonneg.mpr hst_real
  have habs : |(s.1 : ℝ) - t.1| = (t.1 : ℝ) - s.1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hst_real)]
    ring
  rw [habs, ← ENNReal.ofReal_pow hgap_nonneg]

/-- For ordered times in `Set.Icc (0,T)`, the realized Feller branching
diffusion satisfies the quartic increment bound under `P x` with constant `48Tx + 12x²`. -/
private lemma branchingDiffusionKolmogorovOrderedPairBound
    {Ω : Type u} [MeasurableSpace Ω]
    {κ : NNReal → Kernel NNReal NNReal}
    {P : NNReal → ProbabilityMeasure Ω} {Y : NNReal → Ω → NNReal}
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x T : NNReal) :
    ∀ {s t : Set.Icc (0 : NNReal) T}, s.1 ≤ t.1 →
      (∫⁻ ω, edist ((Y s.1 ω : ℝ)) (Y t.1 ω : ℝ) ^ (4 : ℝ) ∂(P x : Measure Ω)) ≤
        ENNReal.ofReal
          ((((48 * T * x + 12 * x ^ 2 : NNReal) : ℝ) * (((t.1 : ℝ) - s.1) ^ 2))) := by
  intro s t hst
  let μ : Measure Ω := (P x : Measure Ω)
  let u : NNReal := t.1 - s.1
  have hu_sq :
      ((u : ℝ) ^ 2) = (((t.1 : ℝ) - s.1) ^ 2) := by
    simp [u, NNReal.coe_sub hst]
  have hinc_int :
      Integrable (fun ω ↦ (((Y t.1 ω : ℝ) - Y s.1 ω) ^ 4)) μ := by
    -- Proof comment: rewrite the ordered pair `(s,t)` into the increment form
    -- `(s, s + (t - s))` used by the existing integrability lemma.
    refine (branchingDiffusion_integrable_increment_pow_four hY hκ x s.1 u).congr ?_
    filter_upwards with ω
    simp [u, add_tsub_cancel_of_le hst]
  have hmoment :
      ∫ ω, (((Y t.1 ω : ℝ) - Y s.1 ω) ^ 4) ∂μ =
        24 * (x : ℝ) * (u : ℝ) ^ 3 +
          12 * (2 * (s.1 : ℝ) * (x : ℝ) + (x : ℝ) ^ 2) * (u : ℝ) ^ 2 := by
    -- Proof comment: the exact fourth-increment identity already exists once the time gap is
    -- named as `u = t - s`.
    simpa [μ, u, add_tsub_cancel_of_le hst] using
      branchingDiffusion_increment_fourth_moment hY hκ x s.1 u
  have hpoly_le :
      24 * (x : ℝ) * (u : ℝ) ^ 3 +
          12 * (2 * (s.1 : ℝ) * (x : ℝ) + (x : ℝ) ^ 2) * (u : ℝ) ^ 2 ≤
        ((48 * T * x + 12 * x ^ 2 : NNReal) : ℝ) * (u : ℝ) ^ 2 := by
    have hs_le_T : (s.1 : ℝ) ≤ T := by exact_mod_cast s.2.2
    have hu_le_t : u ≤ t.1 := by
      exact tsub_le_self
    have hu_le_T : (u : ℝ) ≤ T := by
      exact_mod_cast (le_trans hu_le_t t.2.2)
    have hcoeff :
        (((48 * T * x + 12 * x ^ 2 : NNReal) : ℝ)) =
          48 * (T : ℝ) * (x : ℝ) + 12 * (x : ℝ) ^ 2 := by
      norm_num
    have hx_nonneg : 0 ≤ (x : ℝ) := by positivity
    have hu_sq_nonneg : 0 ≤ (u : ℝ) ^ 2 := by positivity
    have hu_mul_le : (u : ℝ) * (u : ℝ) ^ 2 ≤ T * (u : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonneg_right hu_le_T hu_sq_nonneg
    have hs_mul_le : (s.1 : ℝ) * (u : ℝ) ^ 2 ≤ T * (u : ℝ) ^ 2 := by
      exact mul_le_mul_of_nonneg_right hs_le_T hu_sq_nonneg
    rw [hcoeff, pow_three]
    nlinarith [hu_mul_le, hs_mul_le, hx_nonneg]
  -- Proof comment: convert the quartic `lintegral` back to the explicit real moment identity,
  -- then compare the resulting polynomial with the finite-horizon bound.
  have hedist_eq :
      ∫⁻ ω, edist ((Y s.1 ω : ℝ)) (Y t.1 ω : ℝ) ^ (4 : ℝ) ∂(P x : Measure Ω) =
        ∫⁻ ω, ENNReal.ofReal (((Y t.1 ω : ℝ) - Y s.1 ω) ^ 4) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards with ω
    simpa using
      realEdist_pow_four_eq_ofReal_sub_pow_four (Y s.1 ω) (Y t.1 ω)
  calc
    ∫⁻ ω, edist ((Y s.1 ω : ℝ)) (Y t.1 ω : ℝ) ^ (4 : ℝ) ∂(P x : Measure Ω)
        = ENNReal.ofReal
            (∫ ω, (((Y t.1 ω : ℝ) - Y s.1 ω) ^ 4) ∂μ) := by
            rw [hedist_eq]
            symm
            exact
              MeasureTheory.ofReal_integral_eq_lintegral_ofReal hinc_int
                (Filter.Eventually.of_forall fun ω ↦ by positivity)
    _ = ENNReal.ofReal
          (24 * (x : ℝ) * (u : ℝ) ^ 3 +
            12 * (2 * (s.1 : ℝ) * (x : ℝ) + (x : ℝ) ^ 2) * (u : ℝ) ^ 2) := by
          rw [hmoment]
    _ ≤ ENNReal.ofReal (((48 * T * x + 12 * x ^ 2 : NNReal) : ℝ) * (u : ℝ) ^ 2) := by
          exact ENNReal.ofReal_le_ofReal hpoly_le
    _ = ENNReal.ofReal
          ((((48 * T * x + 12 * x ^ 2 : NNReal) : ℝ) * (((t.1 : ℝ) - s.1) ^ 2))) := by
          rw [hu_sq]

/-- On `[0,T]` under `P x`, the real coordinates of a realized Feller
branching diffusion satisfy the finite-horizon Kolmogorov criterion with exponents `4` and `1`. -/
theorem branchingDiffusion_kolmogorovOnIcc
    {Ω : Type u} [MeasurableSpace Ω]
    {κ : NNReal → Kernel NNReal NNReal}
    {P : NNReal → ProbabilityMeasure Ω} {Y : NNReal → Ω → NNReal}
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x T : NNReal) :
    ∃ C : ℝ≥0, IsKolmogorovProcessOnIcc
      (P x : Measure Ω) (fun t ω ↦ (Y t ω : ℝ)) T (4 : ℝ≥0) (1 : ℝ≥0) C := by
  let C : ℝ≥0 := 48 * T * x + 12 * x ^ 2
  refine ⟨C, ?_⟩
  refine ⟨by positivity, by positivity, ?_⟩
  refine IsKolmogorovProcess.mk_of_secondCountableTopology ?_ ?_ (by positivity) (by norm_num)
  · intro t
    -- Proof comment: each restricted time slice is measurable because the realization is
    -- measurable at every ambient time.
    exact
      (continuous_subtype_val : Continuous fun y : NNReal ↦ (y : ℝ)).measurable.comp
        (hY.measurable_process t.1)
  · intro s t
    -- Proof comment: use the ordered-pair bound when `s ≤ t`, and otherwise swap the pair and
    -- exploit symmetry of `edist` in both the state and time coordinates.
    by_cases hst : s.1 ≤ t.1
    · have hq : (1 + ((1 : ℝ≥0) : ℝ)) = (2 : ℝ) := by norm_num
      have hcoeff_nonneg : 0 ≤ ((C : ℝ≥0) : ℝ) := by
        positivity
      have hbranch :
          (∫⁻ ω, edist ((fun t ω ↦ (Y t ω : ℝ)) s ω) ((fun t ω ↦ (Y t ω : ℝ)) t ω) ^
              ((4 : ℝ≥0) : ℝ) ∂(P x : Measure Ω)) ≤
            ENNReal.ofNNReal C * edist s t ^ (2 : ℝ) := by
        rw [subtypeIccEdistPowTwoEqOfLe hst]
        calc
          ∫⁻ ω, edist ((fun t ω ↦ (Y t ω : ℝ)) s ω) ((fun t ω ↦ (Y t ω : ℝ)) t ω) ^ (4 : ℝ)
              ∂(P x : Measure Ω)
              ≤ ENNReal.ofReal (((C : ℝ≥0) : ℝ) * (((t.1 : ℝ) - s.1) ^ 2)) := by
                simpa [C] using
                  branchingDiffusionKolmogorovOrderedPairBound hY hκ x T (s := s) (t := t) hst
          _ = ENNReal.ofNNReal C * ENNReal.ofReal (((t.1 : ℝ) - s.1) ^ 2) := by
              rw [ENNReal.ofReal_mul hcoeff_nonneg, ENNReal.coe_nnreal_eq]
      convert hbranch using 1
      norm_num
    · have hts : t.1 ≤ s.1 := le_of_not_ge hst
      have hswap :=
        branchingDiffusionKolmogorovOrderedPairBound hY hκ x T (s := t) (t := s) hts
      have hq : (1 + ((1 : ℝ≥0) : ℝ)) = (2 : ℝ) := by norm_num
      have hcoeff_nonneg : 0 ≤ ((C : ℝ≥0) : ℝ) := by
        positivity
      have hbranch :
          (∫⁻ ω, edist ((fun t ω ↦ (Y t ω : ℝ)) s ω) ((fun t ω ↦ (Y t ω : ℝ)) t ω) ^
              ((4 : ℝ≥0) : ℝ) ∂(P x : Measure Ω)) ≤
            ENNReal.ofNNReal C * edist s t ^ (2 : ℝ) := by
        rw [edist_comm, subtypeIccEdistPowTwoEqOfLe hts]
        calc
          ∫⁻ ω, edist ((fun t ω ↦ (Y t ω : ℝ)) s ω) ((fun t ω ↦ (Y t ω : ℝ)) t ω) ^ (4 : ℝ)
              ∂(P x : Measure Ω)
              = ∫⁻ ω, edist ((fun t ω ↦ (Y t ω : ℝ)) t ω) ((fun t ω ↦ (Y t ω : ℝ)) s ω) ^ (4 : ℝ)
                  ∂(P x : Measure Ω) := by
                    refine lintegral_congr_ae ?_
                    filter_upwards with ω
                    rw [edist_comm]
          _ ≤ ENNReal.ofReal (((C : ℝ≥0) : ℝ) * (((s.1 : ℝ) - t.1) ^ 2)) := by
              simpa [C] using hswap
          _ = ENNReal.ofNNReal C * ENNReal.ofReal (((s.1 : ℝ) - t.1) ^ 2) := by
              rw [ENNReal.ofReal_mul hcoeff_nonneg, ENNReal.coe_nnreal_eq]
      convert hbranch using 1
      norm_num

/-- A Markov realization of Feller branching Laplace rows admits an `NNReal`-valued
modification on the original sample space with almost surely continuous paths under `P x`. -/
theorem IsMarkovProcessRealization.exists_fellerContinuousVersionAtStart
    {Ω : Type u} [MeasurableSpace Ω]
    {κ : NNReal → Kernel NNReal NNReal}
    {P : NNReal → ProbabilityMeasure Ω} {Y : NNReal → Ω → NNReal}
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x : NNReal) :
    ∃ Ycx : NNReal → Ω → NNReal,
      AreModifications (P x : Measure Ω) Y Ycx ∧
        HasAlmostSurelyContinuousPaths (P x : Measure Ω) Ycx := by
  let Yr : NNReal → Ω → ℝ := fun t ω ↦ (Y t ω : ℝ)
  have hkolm :
      ∀ T : NNReal, ∃ C : ℝ≥0,
        IsKolmogorovProcessOnIcc (P x : Measure Ω) Yr T (4 : ℝ≥0) (1 : ℝ≥0) C := by
    intro T
    simpa [Yr] using branchingDiffusion_kolmogorovOnIcc hY hκ x T
  rcases existsContinuousRealModificationOfKolmogorov (μ := (P x : Measure Ω)) (X := Yr) hkolm with
    ⟨YrC, hmod, hcont⟩
  -- Proof comment: once the real-valued continuous version exists, `Real.toNNReal` transports it
  -- back to an `NNReal`-valued continuous version of the original process.
  exact
    continuousNnrealVersionOfRealModification (μ := (P x : Measure Ω)) (Ynn := Y)
      (Yr := Yr) (YrC := YrC) hmod (fun t ω ↦ rfl) hcont

/-- A kernel family with Feller branching Laplace rows admits a Markov realization `Y`
and one process `Yc` on the same measurable space. Under each initial law `P x`,
`Yc` is a modification of `Y` with almost surely continuous paths. -/
theorem HasFellerBranchingLaplaceRows.exists_continuous_version
    {κ : NNReal → Kernel NNReal NNReal} (hκ : HasFellerBranchingLaplaceRows κ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Y : NNReal → Ω → NNReal)
      (P : NNReal → ProbabilityMeasure Ω) (Yc : NNReal → Ω → NNReal),
        IsMarkovProcessRealization κ P Y ∧
          ∀ x : NNReal,
            AreModifications (P x : Measure Ω) Y Yc ∧
              HasAlmostSurelyContinuousPaths (P x : Measure Ω) Yc := by
  have hrealization :
      ∃ (Ω : Type u), ∃ _ : MeasurableSpace Ω, ∃ Y : NNReal → Ω → NNReal,
        ∃ P : NNReal → ProbabilityMeasure Ω, IsMarkovProcessRealization κ P Y := by
    exact
      (show
          ∃ (Ω : Type u), ∃ _ : MeasurableSpace Ω, ∃ Y : NNReal → Ω → NNReal,
            ∃ P : NNReal → ProbabilityMeasure Ω, IsMarkovProcessRealization κ P Y from
        HasFellerBranchingLaplaceRows.exists_realization hκ)
  rcases hrealization with ⟨Ω, mΩ, Y, P, hY⟩
  have hstart :
      ∀ x : NNReal, ∃ Ycx : NNReal → Ω → NNReal,
        AreModifications (P x : Measure Ω) Y Ycx ∧
          HasAlmostSurelyContinuousPaths (P x : Measure Ω) Ycx := by
    intro x
    exact hY.exists_fellerContinuousVersionAtStart hκ x
  classical
  choose Ystart hYstart using hstart
  let Yc : NNReal → Ω → NNReal := fun t ω ↦ Ystart (Y 0 ω) t ω
  refine ⟨Ω, mΩ, Y, P, Yc, hY, ?_⟩
  intro x
  have hinit :
      (fun ω ↦ Y 0 ω) =ᵐ[(P x : Measure Ω)] fun _ ↦ x := by
    have hmap0 :
        (P x : Measure Ω).map (Y 0) = Measure.dirac x := by
      calc
        (P x : Measure Ω).map (Y 0) = κ 0 x := hY.transition_eq x 0
        _ = Measure.dirac x := by
          simpa [Kernel.id_apply] using
            congrArg (fun k : Kernel NNReal NNReal ↦ k x)
              (HasFellerBranchingLaplaceRows.zero_eq_id hκ)
    have hzero_pre :
        (P x : Measure Ω) ((Y 0) ⁻¹' (({x} : Set NNReal)ᶜ)) = 0 := by
      simpa [Measure.map_apply (hY.measurable_process 0) (MeasurableSet.singleton _).compl] using
        congrArg (fun ν : Measure NNReal ↦ ν (({x} : Set NNReal)ᶜ)) hmap0
    rw [Filter.EventuallyEq, ae_iff]
    simpa using! hzero_pre
  refine ⟨?_, ?_⟩
  · intro t
    -- Proof comment: on the full-measure event `{Y 0 = x}`, the global version specializes to
    -- the chosen startwise version `Ystart x`.
    filter_upwards [hinit, (hYstart x).1 t] with ω hω0 hωt
    simpa [Yc, hω0] using hωt
  · filter_upwards [hinit, (hYstart x).2] with ω hω0 hωcont
    -- Proof comment: the sample path of the global process agrees with the chosen startwise
    -- continuous path on the same full-measure event.
    have hpath : processPath Yc ω = processPath (Ystart x) ω := by
      funext t
      simp [processPath, Yc, hω0]
    simpa [hpath] using hωcont

end ProbabilityTheory
