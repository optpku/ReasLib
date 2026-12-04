module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import ReasLib.Probability.LargeDeviations.Basic
public import ReasLib.Probability.LargeDeviations.RateFunction
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.MeasureTheory.Measure.Measurability
import ReasLib.Analysis.Asymptotics.SmallNoiseExpGrowth
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Varadhan's lemma

For a family of probability measures satisfying a large deviations principle with a good rate
function `I`, Varadhan's lemma identifies the limit of the scaled logarithm of
`∫ exp (φ / ε) dμ_ε` as the supremum of `φ - I`. The potential is continuous, and the
upper tail of the integral becomes negligible on the exponential scale.

This module defines the full and upper-tail Laplace functionals and derives the tail condition
from an exponential moment bound for a multiple of the potential. It also proves a lower bound
for integrals over open sets and an upper bound for integrals over closed sets.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

public section

open Filter MeasureTheory Topology
open scoped Topology BigOperators NNReal ENNReal

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E]

/-- The `ℝ≥0∞`-valued exponential Laplace functional `∫ exp (φ / ε) dμ_ε` of a
positive-indexed family of probability measures. -/
@[expose] def varadhanLaplaceFunctional
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (ε : PositiveParameter) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂(μ ε : Measure E)

-- Proof sketch: unfold `varadhanLaplaceFunctional`.
/-- Unfolding `varadhanLaplaceFunctional` gives the exponential integral
`∫ exp (φ(x) / ε) μ_ε(dx)` as an `ℝ≥0∞`-valued `lintegral`. -/
theorem varadhanLaplaceFunctional_def
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (ε : PositiveParameter) :
    varadhanLaplaceFunctional μ φ ε =
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂(μ ε : Measure E) := by
  -- The declaration is definitional, so unfolding the owner gives the target integral verbatim.
  rfl

/-- The tail-truncated exponential Laplace functional over the set `{x | M ≤ φ x}`. -/
@[expose] def varadhanTailLaplaceFunctional
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (M : ℝ) (ε : PositiveParameter) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict {x | M ≤ φ x})

-- Proof sketch: unfold `varadhanTailLaplaceFunctional`.
/-- Unfolding `varadhanTailLaplaceFunctional` gives the exponential integral restricted to the tail
set `{x | M ≤ φ x}`. -/
theorem varadhanTailLaplaceFunctional_def
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (M : ℝ) (ε : PositiveParameter) :
    varadhanTailLaplaceFunctional μ φ M ε =
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict {x | M ≤ φ x}) :=
  by
  -- The tail functional was defined by this restricted `lintegral`, so the statement is `rfl`.
  rfl

/-- The Laplace functional restricted to the tail `{x | M ≤ φ x}` is bounded above by
the full Laplace functional for the shifted amplified potential `x ↦ α * φ x - (α - 1) * M`. -/
private theorem tailLaplaceFunctional_le_shiftedMoment
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (hφ : Measurable φ)
    {α : ℝ} (hα : 1 < α) (M : ℝ) (ε : PositiveParameter) :
    varadhanTailLaplaceFunctional μ φ M ε ≤
      varadhanLaplaceFunctional μ (fun x ↦ α * φ x - (α - 1) * M) ε := by
  have hTailSet : MeasurableSet {x | M ≤ φ x} := hφ measurableSet_Ici
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  -- Proof comment: rewrite the restricted integral as an indicator integral and dominate the
  -- integrand pointwise on and off the tail set.
  rw [varadhanTailLaplaceFunctional_def, varadhanLaplaceFunctional_def]
  rw [← lintegral_indicator hTailSet]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : M ≤ φ x
  · have hLinear : φ x ≤ α * φ x - (α - 1) * M := by
      nlinarith [hx, hα1]
    have hDiv : φ x / (ε : ℝ) ≤ (α * φ x - (α - 1) * M) / (ε : ℝ) := by
      exact (div_le_div_iff_of_pos_right ε.2).2 hLinear
    simp [hx, ENNReal.ofReal_le_ofReal, Real.exp_le_exp.mpr hDiv]
  · have hx' : ¬ x ∈ {x | M ≤ φ x} := hx
    simp [hx']

/-- Subtracting a constant from the potential pulls out the exponential
factor `exp (-c / ε)` from the Laplace functional. -/
private theorem laplaceFunctional_sub_const_eq
    (μ : PositiveProbabilityFamily E) (ψ : E → ℝ) (c : ℝ) (ε : PositiveParameter) :
    varadhanLaplaceFunctional μ (fun x ↦ ψ x - c) ε =
      ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) * varadhanLaplaceFunctional μ ψ ε := by
  have hε0 : (ε : ℝ) ≠ 0 := ne_of_gt ε.2
  have hPointwise :
      ∀ x : E,
        ENNReal.ofReal (Real.exp ((ψ x - c) / (ε : ℝ))) =
          ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) *
            ENNReal.ofReal (Real.exp (ψ x / (ε : ℝ))) := by
    intro x
    have hSplit : (ψ x - c) / (ε : ℝ) = -c / (ε : ℝ) + ψ x / (ε : ℝ) := by
      field_simp [hε0]
      ring
    -- Proof comment: the exponential of the shifted exponent factors into the constant weight and
    -- the original Laplace integrand.
    rw [hSplit, Real.exp_add, ← ENNReal.ofReal_mul (by positivity)]
  -- Proof comment: after the pointwise factorization, move the constant factor outside the
  -- `lintegral`.
  calc
    varadhanLaplaceFunctional μ (fun x ↦ ψ x - c) ε
      = ∫⁻ x, ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) *
          ENNReal.ofReal (Real.exp (ψ x / (ε : ℝ))) ∂(μ ε : Measure E) := by
            rw [varadhanLaplaceFunctional_def]
            refine lintegral_congr_ae ?_
            exact Filter.Eventually.of_forall hPointwise
    _ = ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (ψ x / (ε : ℝ))) ∂(μ ε : Measure E) := by
            rw [lintegral_const_mul' _ _ (by simp)]
    _ = ENNReal.ofReal (Real.exp (-c / (ε : ℝ))) * varadhanLaplaceFunctional μ ψ ε := by
          rw [varadhanLaplaceFunctional_def]

/-- The scaled logarithmic tail exponent is bounded by the affine shift
coming from the amplified moment exponent. -/
private theorem tailLaplaceExponent_le_affineMomentExponent
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (hφ : Measurable φ)
    {α : ℝ} (hα : 1 < α) (M : ℝ) (ε : PositiveParameter) :
    ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M ε) ≤
      ((-((α - 1) * M) : ℝ) : EReal) +
        ((ε : ℝ) : EReal) *
          ENNReal.log (varadhanLaplaceFunctional μ (fun x ↦ α * φ x) ε) := by
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hTailLog :
      ENNReal.log (varadhanTailLaplaceFunctional μ φ M ε) ≤
        ENNReal.log
          (varadhanLaplaceFunctional μ (fun x ↦ α * φ x - (α - 1) * M) ε) := by
    exact ENNReal.log_le_log <|
      tailLaplaceFunctional_le_shiftedMoment
        (μ := μ) (φ := φ) hφ hα M ε
  have hMul :
      ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M ε) ≤
        ((ε : ℝ) : EReal) *
          ENNReal.log
            (varadhanLaplaceFunctional μ (fun x ↦ α * φ x - (α - 1) * M) ε) := by
    exact mul_le_mul_of_nonneg_left hTailLog hε
  have hcancel :
      (ε : ℝ) * (-((α - 1) * M) / (ε : ℝ)) = -((α - 1) * M) := by
    field_simp [show (ε : ℝ) ≠ 0 by exact ne_of_gt ε.2]
  have hFirstTerm :
      ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (-((α - 1) * M) / (ε : ℝ)))) =
        ((-((α - 1) * M) : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), ← EReal.coe_mul, Real.log_exp, hcancel]
  -- Proof comment: rewrite the shifted Laplace functional by separating the constant shift and
  -- then take logarithms.
  calc
    ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M ε)
      ≤ ((ε : ℝ) : EReal) *
          ENNReal.log
            (varadhanLaplaceFunctional μ (fun x ↦ α * φ x - (α - 1) * M) ε) := hMul
    _ = ((ε : ℝ) : EReal) *
          ENNReal.log
            (ENNReal.ofReal (Real.exp (-((α - 1) * M) / (ε : ℝ))) *
              varadhanLaplaceFunctional μ (fun x ↦ α * φ x) ε) := by
            rw [laplaceFunctional_sub_const_eq
              (μ := μ) (ψ := fun x ↦ α * φ x) ((α - 1) * M) ε]
    _ = ((ε : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (-((α - 1) * M) / (ε : ℝ)))) +
            ((ε : ℝ) : EReal) *
              ENNReal.log (varadhanLaplaceFunctional μ (fun x ↦ α * φ x) ε) := by
            rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top hε (by simp)]
    _ = ((-((α - 1) * M) : ℝ) : EReal) +
          ((ε : ℝ) : EReal) *
            ENNReal.log (varadhanLaplaceFunctional μ (fun x ↦ α * φ x) ε) := by
          rw [hFirstTerm]

/-- If `φ` is measurable and there exists
`α > 1` such that
`limsup_{ε→0+} ε log ∫ exp (α φ / ε) dμ_ε < ∞`, then the tail condition
`inf_{M > 0} limsup_{ε→0+} ε log ∫ exp (φ / ε) 𝟙_{ {φ ≥ M} } dμ_ε = -∞` from Varadhan's lemma
holds. -/
theorem varadhan_tail_condition_of_moment_condition
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (hφ : Measurable φ)
    (hmoment :
      ∃ α > 1,
        Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log
              (varadhanLaplaceFunctional μ (fun x ↦ α * φ x) ε))
          positiveParameterFilter < ⊤) :
    sInf (Set.range fun M : {M : ℝ // 0 < M} ↦
      Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M.1 ε))
        positiveParameterFilter) = (⊥ : EReal) := by
  rcases hmoment with ⟨α, hα, hMomentTop⟩
  let momentExponent : PositiveParameter → EReal := fun ε ↦
    ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ (fun x ↦ α * φ x) ε)
  let B : EReal := Filter.limsup momentExponent positiveParameterFilter
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hTailLimsup :
      ∀ M : ℝ,
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M ε))
            positiveParameterFilter ≤
          ((-((α - 1) * M) : ℝ) : EReal) + B := by
    intro M
    let c : EReal := ((-((α - 1) * M) : ℝ) : EReal)
    have hPointwise :
        ∀ ε : PositiveParameter,
          ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M ε) ≤
            c + momentExponent ε := by
      intro ε
      simpa [momentExponent, c] using
        tailLaplaceExponent_le_affineMomentExponent
          (μ := μ) (φ := φ) hφ hα M ε
    have hPointwiseLimsup :
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M ε))
            positiveParameterFilter ≤
          Filter.limsup
            (fun ε : PositiveParameter ↦ c + momentExponent ε)
            positiveParameterFilter := by
      exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hPointwise)
    have hAddLimsup :
        Filter.limsup (fun ε : PositiveParameter ↦ c + momentExponent ε) positiveParameterFilter ≤
          c + B := by
      have hConstLimsupBot :
          Filter.limsup (fun _ : PositiveParameter ↦ c) positiveParameterFilter ≠ ⊥ := by
        simpa [Filter.limsup_const, c] using
          (EReal.coe_ne_bot (-((α - 1) * M)))
      have hConstLimsupTop :
          Filter.limsup (fun _ : PositiveParameter ↦ c) positiveParameterFilter ≠ ⊤ := by
        simpa [Filter.limsup_const, c] using
          (EReal.coe_ne_top (-((α - 1) * M)))
      simpa only [B, Filter.limsup_const, Pi.add_def] using
        (EReal.limsup_add_le
          (u := fun _ : PositiveParameter ↦ c)
          (v := momentExponent) (f := positiveParameterFilter)
          (Or.inl hConstLimsupBot) (Or.inl hConstLimsupTop))
    simpa [c] using hPointwiseLimsup.trans hAddLimsup
  obtain ⟨C, hBC, _⟩ := EReal.exists_between_coe_real (x := B) hMomentTop
  -- Proof comment: every real threshold is beaten by some positive cutoff `M`, because the
  -- affine upper bound `-((α - 1) * M) + B` tends to `-∞` as `M → ∞`.
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (C - y) / (α - 1) < n := exists_nat_gt ((C - y) / (α - 1))
  let M : {M : ℝ // 0 < M} := ⟨n + 1, by positivity⟩
  have hMbound : (C - y) / (α - 1) < M.1 := by
    change (C - y) / (α - 1) < ((n : ℝ) + 1)
    exact lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
  have hAffine_lt : ((-((α - 1) * M.1) : ℝ) : EReal) + C < y := by
    have hAffineReal : -((α - 1) * M.1) + C < y := by
      have hMul : C - y < (α - 1) * M.1 := by
        have hMul' : C - y < M.1 * (α - 1) := by
          exact (div_lt_iff₀ hα1).1 hMbound
        simpa [mul_comm] using hMul'
      linarith
    rw [← EReal.coe_add]
    exact_mod_cast hAffineReal
  have hTailLt :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M.1 ε))
          positiveParameterFilter < y := by
    refine lt_of_le_of_lt (hTailLimsup M.1) ?_
    exact lt_trans (EReal.add_lt_add_left_coe hBC (-((α - 1) * M.1))) hAffine_lt
  exact lt_of_le_of_lt (sInf_le (Set.mem_range.mpr ⟨M, rfl⟩)) hTailLt

/-- Continuity gives an open neighborhood on which `φ` stays above the
chosen lower threshold `φ x - δ`. -/
private theorem exists_openLowerControlNeighborhood
    [TopologicalSpace E]
    [BorelSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) {x : E} {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, φ x - δ ≤ φ y := by
  refine ⟨φ ⁻¹' Set.Ioi (φ x - δ), hφ.isOpen_preimage _ isOpen_Ioi, ?_, ?_⟩
  · -- Proof comment: `φ x` is strictly larger than the threshold `φ x - δ`, so `x` belongs to
    -- the chosen preimage neighborhood.
    simp [sub_lt_self_iff, hδ]
  · -- Proof comment: membership in the preimage is exactly the desired lower bound on `φ`.
    intro y hy
    exact le_of_lt hy

/-- A pointwise lower control `c ≤ φ` on a measurable set `U` turns the
restricted mass of `U` into a pointwise lower bound for the Laplace exponent. -/
private theorem lowerControlOnSet_le_laplaceExponent
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) {U : Set E} (hU : MeasurableSet U) {c : ℝ}
    (hLower : ∀ y ∈ U, c ≤ φ y) :
    ∀ ε : PositiveParameter,
      (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U ε ≤
        ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε) := by
  intro ε
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hPointwise :
      ∫⁻ y, U.indicator (fun _ : E ↦ ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) y ∂(μ ε : Measure E) ≤
        varadhanLaplaceFunctional μ φ ε := by
    -- Proof comment: on `U` the integrand is bounded below by `exp (c / ε)`, and outside `U` the
    -- indicator vanishes.
    rw [varadhanLaplaceFunctional_def]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ U
    · have hyc : c / (ε : ℝ) ≤ φ y / (ε : ℝ) := by
        exact (div_le_div_iff_of_pos_right ε.2).2 (hLower y hy)
      simp [hy, ENNReal.ofReal_le_ofReal, Real.exp_le_exp.mpr hyc]
    · simp [hy]
  have hIndicator :
      ∫⁻ y, U.indicator (fun _ : E ↦ ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) y ∂(μ ε : Measure E) =
        ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) U) := by
    -- Proof comment: integrating the constant indicator over `U` is the restricted constant
    -- integral, hence the constant times the mass of `U`.
    rw [lintegral_indicator hU]
    simp [Measure.restrict_apply]
  have hLog :
      ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) U)) ≤
        ENNReal.log (varadhanLaplaceFunctional μ φ ε) := by
    rw [hIndicator] at hPointwise
    exact ENNReal.log_le_log hPointwise
  have hMul :
      ((ε : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) U)) ≤
        ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε) := by
    exact mul_le_mul_of_nonneg_left hLog hε
  have hcancelReal : (ε : ℝ) * (c / (ε : ℝ)) = c := by
    field_simp [show (ε : ℝ) ≠ 0 by exact ne_of_gt ε.2]
  have hFirstTerm :
      ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) = (c : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), ← EReal.coe_mul, Real.log_exp, hcancelReal]
  -- Proof comment: after taking logarithms, the exponential prefactor contributes exactly `c`.
  calc
    (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U ε
        = (c : EReal) + ((ε : ℝ) : EReal) * ENNReal.log ((μ ε : Measure E) U) := by
            simp [scaledLogMassAlong_def]
    _ = ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) +
          ((ε : ℝ) : EReal) * ENNReal.log ((μ ε : Measure E) U) := by
            rw [hFirstTerm]
    _ = ((ε : ℝ) : EReal) *
          (ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) +
            ENNReal.log ((μ ε : Measure E) U)) := by
            rw [← EReal.left_distrib_of_nonneg_of_ne_top hε (by simp)]
    _ = ((ε : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) U)) := by
            rw [ENNReal.log_mul_add]
    _ ≤ ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε) := hMul

/-- Every scaled logarithmic mass is nonpositive for a probability
family, because every event has mass at most `1`. -/
private theorem scaledLogMassAlong_nonpos_of_probability
    (μ : PositiveProbabilityFamily E) {s : Set E} (ε : PositiveParameter) :
    scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id s ε ≤ 0 := by
  -- Proof comment: probability masses are bounded by `1`, hence their logarithms are nonpositive,
  -- and the positive prefactor `ε` preserves that sign.
  rw [scaledLogMassAlong_def]
  have hMass : ((μ ε : Measure E) s) ≤ 1 := by
    calc
      (μ ε : Measure E) s ≤ (μ ε : Measure E) Set.univ := measure_mono (Set.subset_univ s)
      _ = 1 := by simp
  have hLog : ENNReal.log ((μ ε : Measure E) s) ≤ 0 := by
    simpa using
      (ENNReal.log_le_log hMass :
        ENNReal.log ((μ ε : Measure E) s) ≤ ENNReal.log (1 : ℝ≥0∞))
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  exact mul_nonpos_of_nonneg_of_nonpos hε hLog

/-- A pointwise upper control `φ ≤ c` on a measurable set `A` bounds
the restricted Laplace exponent by `c` plus the scaled logarithmic mass of `A`. -/
private theorem upperControlOnSet_laplaceExponent_le
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) {A : Set E} (hA : MeasurableSet A) {c : ℝ}
    (hUpper : ∀ y ∈ A, φ y ≤ c) :
    ∀ ε : PositiveParameter,
      ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A)) ≤
        (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id A ε := by
  intro ε
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hPointwise :
      ∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A) ≤
        ∫⁻ y, A.indicator (fun _ : E ↦ ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) y
          ∂(μ ε : Measure E) := by
    -- Proof comment: on `A` the exponential integrand is bounded above by the constant
    -- `exp (c / ε)`, and outside `A` the indicator vanishes.
    rw [← lintegral_indicator hA]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ A
    · have hyc : φ y / (ε : ℝ) ≤ c / (ε : ℝ) := by
        exact (div_le_div_iff_of_pos_right ε.2).2 (hUpper y hy)
      simp [hy, ENNReal.ofReal_le_ofReal, Real.exp_le_exp.mpr hyc]
    · simp [hy]
  have hIndicator :
      ∫⁻ y, A.indicator (fun _ : E ↦ ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) y ∂(μ ε : Measure E) =
        ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) A) := by
    -- Proof comment: integrating a constant indicator over `A` gives the constant times the mass
    -- of `A`.
    rw [lintegral_indicator hA]
    simp [Measure.restrict_apply]
  have hLog :
      ENNReal.log
          (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A)) ≤
        ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) A)) := by
    rw [hIndicator] at hPointwise
    exact ENNReal.log_le_log hPointwise
  have hMul :
      ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A)) ≤
        ((ε : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) A)) := by
    exact mul_le_mul_of_nonneg_left hLog hε
  have hcancelReal : (ε : ℝ) * (c / (ε : ℝ)) = c := by
    field_simp [show (ε : ℝ) ≠ 0 by exact ne_of_gt ε.2]
  have hFirstTerm :
      ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) = (c : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), ← EReal.coe_mul, Real.log_exp, hcancelReal]
  -- Proof comment: after taking logarithms, the exponential prefactor contributes exactly `c`,
  -- leaving the scaled logarithmic mass of `A`.
  calc
    ((ε : ℝ) : EReal) *
        ENNReal.log
          (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A))
      ≤ ((ε : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) A)) := hMul
    _ = ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) +
          ((ε : ℝ) : EReal) * ENNReal.log ((μ ε : Measure E) A) := by
            rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top hε (by simp)]
    _ = (c : EReal) + ((ε : ℝ) : EReal) * ENNReal.log ((μ ε : Measure E) A) := by
          rw [hFirstTerm]
    _ = (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id A ε := by
          simp [scaledLogMassAlong_def]

/-- An open neighborhood on which `φ` is bounded below yields the
corresponding lower bound for the liminf Laplace exponent via the LDP open lower bound. -/
private theorem laplaceLiminfLowerBound_of_openLowerControl
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hLDP : HasLargeDeviationsPrinciple μ I) {x : E} {U : Set E}
    (hU : IsOpen U) (hxU : x ∈ U) {c : ℝ} (hLower : ∀ y ∈ U, c ≤ φ y) :
    (c : EReal) - (I x : EReal) ≤
      Filter.liminf
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε))
        positiveParameterFilter := by
  have hOpenLower :
      -sInf ((fun y ↦ (I y : EReal)) '' U) ≤
        Filter.liminf (scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U)
          positiveParameterFilter := by
    -- Proof comment: this is exactly the open-set lower bound from the assumed LDP.
    simpa using hLDP.open_lower_bound (U := U) hU
  have hsInf_le :
      sInf ((fun y ↦ (I y : EReal)) '' U) ≤ (I x : EReal) := by
    -- Proof comment: the center point `x` lies in `U`, so its value bounds the infimum from
    -- above.
    exact sInf_le ⟨x, hxU, rfl⟩
  have hNeg :
      -(I x : EReal) ≤ -sInf ((fun y ↦ (I y : EReal)) '' U) := by
    exact EReal.neg_le_neg_iff.2 hsInf_le
  have hLowerPointwise :
      ∀ ε : PositiveParameter,
        (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U ε ≤
          ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε) :=
    lowerControlOnSet_le_laplaceExponent (μ := μ) (φ := φ) hU.measurableSet hLower
  have hLiminfAdd :
      (c : EReal) +
          Filter.liminf (scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U)
            positiveParameterFilter ≤
        Filter.liminf
          (fun ε : PositiveParameter ↦
            (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U ε)
          positiveParameterFilter := by
    simpa only [Filter.liminf_const, Pi.add_def] using
      (EReal.le_liminf_add
        (u := fun _ : PositiveParameter ↦ (c : EReal))
        (v := scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U)
        (f := positiveParameterFilter))
  have hLiminfMono :
      Filter.liminf
          (fun ε : PositiveParameter ↦
            (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U ε)
          positiveParameterFilter ≤
        Filter.liminf
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε))
          positiveParameterFilter := by
    exact liminf_le_liminf <| Eventually.of_forall hLowerPointwise
  -- Proof comment: add the open-set LDP bound to the deterministic contribution `c`, then compare
  -- with the liminf of the full Laplace exponent.
  calc
    (c : EReal) - (I x : EReal) = (c : EReal) + (-(I x : EReal)) := by
      rw [sub_eq_add_neg]
    _ ≤ (c : EReal) + (-sInf ((fun y ↦ (I y : EReal)) '' U)) := by
      gcongr
    _ ≤ (c : EReal) +
          Filter.liminf (scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U)
            positiveParameterFilter := by
      gcongr
    _ ≤ Filter.liminf
          (fun ε : PositiveParameter ↦
            (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U ε)
          positiveParameterFilter := hLiminfAdd
    _ ≤ Filter.liminf
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε))
          positiveParameterFilter := hLiminfMono

/-- Splitting the Laplace integral at the cutoff `M` separates the
bounded part `{φ < M}` from the tail part `{M ≤ φ}`. -/
private theorem varadhanLaplaceFunctional_splitAt
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (hφ : Continuous φ) (M : ℝ)
    (ε : PositiveParameter) :
    varadhanLaplaceFunctional μ φ ε =
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict {x | φ x < M}) +
        varadhanTailLaplaceFunctional μ φ M ε := by
  let s : Set E := {x | φ x < M}
  have hs : MeasurableSet s := (hφ.isOpen_preimage _ isOpen_Iio).measurableSet
  have hcompl : sᶜ = {x | M ≤ φ x} := by
    ext x
    simp [s]
  -- Proof comment: decompose the measure into the restriction to `s` and its complement, then
  -- identify the complement with the tail region.
  calc
    varadhanLaplaceFunctional μ φ ε
        = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            (((μ ε : Measure E).restrict s) + ((μ ε : Measure E).restrict sᶜ)) := by
              rw [varadhanLaplaceFunctional_def, Measure.restrict_add_restrict_compl hs]
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict s) +
          ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict sᶜ) := by
            rw [lintegral_add_measure]
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict {x | φ x < M}) +
          varadhanTailLaplaceFunctional μ φ M ε := by
            rw [hcompl, varadhanTailLaplaceFunctional_def]

/-- The scaled logarithmic mass of a closed set under the pushforward
law of `φ` is exactly the scaled logarithmic mass of its preimage under the original law. -/
private theorem scaledLogMassAlong_pushforward_eq
    (μ : PositiveProbabilityFamily E) {φ : E → ℝ} (hφ : Measurable φ) {C : Set ℝ}
    (hC : MeasurableSet C) :
    ∀ ε : PositiveParameter,
      scaledLogMassAlong
          (fun ε ↦ Measure.map φ (μ ε : Measure E))
          id C ε =
        scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id (φ ⁻¹' C) ε := by
  intro ε
  -- Proof comment: `ProbabilityMeasure.map_apply'` rewrites the pushforward mass of `C` as the
  -- original mass of the preimage `φ ⁻¹' C`, and the logarithmic prefactor is unchanged.
  rw [scaledLogMassAlong_def, scaledLogMassAlong_def, Measure.map_apply hφ hC]

/-- Rewriting the full Laplace integral against the pushforward law of
`φ` moves the exponential weight from `E` to `ℝ`. -/
private theorem pushforwardLaplaceFunctional_eq
    (μ : PositiveProbabilityFamily E) {φ : E → ℝ} (hφ : Measurable φ)
    (ε : PositiveParameter) :
    varadhanLaplaceFunctional μ φ ε =
      ∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
        (Measure.map φ (μ ε : Measure E)) := by
  have hIntegrand :
      AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t / (ε : ℝ))))
        (Measure.map φ (μ ε : Measure E)) := by
    fun_prop
  -- Proof comment: `lintegral_map'` transports the integral through the measurable map `φ`.
  simpa [varadhanLaplaceFunctional_def] using
    (MeasureTheory.lintegral_map' hIntegrand hφ.aemeasurable).symm

/-- The tail Laplace integral over `{x | M ≤ φ x}` is the Laplace
integral over `Set.Ici M` for the pushforward law of `φ`. -/
private theorem pushforwardTailLaplaceFunctional_eq
    (μ : PositiveProbabilityFamily E) {φ : E → ℝ} (hφ : Measurable φ) (M : ℝ)
    (ε : PositiveParameter) :
    varadhanTailLaplaceFunctional μ φ M ε =
      ∫⁻ t,
        (Set.Ici M).indicator (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t / (ε : ℝ)))) t
        ∂(Measure.map φ (μ ε : Measure E)) := by
  have hIntegrand :
      Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t / (ε : ℝ)))) := by
    fun_prop
  rw [varadhanTailLaplaceFunctional_def, lintegral_indicator measurableSet_Ici,
    setLIntegral_map measurableSet_Ici hIntegrand hφ]
  rfl

/-- The LDP closed upper bound transfers to the pushforward laws of
`φ` after rewriting closed sets in `ℝ` as their preimages in `E`. -/
private theorem pushforwardClosedUpperBound_preimageInf
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) {φ : E → ℝ} (hφ : Continuous φ)
    (hLDP : HasLargeDeviationsPrinciple μ I) {C : Set ℝ} (hC : IsClosed C) :
    Filter.limsup
        (scaledLogMassAlong
          (fun ε ↦ Measure.map φ (μ ε : Measure E))
          id C)
        positiveParameterFilter ≤
      -sInf ((fun x ↦ (I x : EReal)) '' (φ ⁻¹' C)) := by
  have hRewrite :
      scaledLogMassAlong
          (fun ε ↦ Measure.map φ (μ ε : Measure E))
          id C =
        scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id (φ ⁻¹' C) := by
    funext ε
    exact scaledLogMassAlong_pushforward_eq
      (μ := μ) (hφ := hφ.measurable) hC.measurableSet ε
  -- Proof comment: after the pointwise rewrite, the pushforward bound is exactly the assumed
  -- closed-set upper bound for the preimage `φ ⁻¹' C`.
  simpa [hRewrite] using
    hLDP.closed_upper_bound (C := φ ⁻¹' C) (IsClosed.preimage hφ hC)

omit [MeasurableSpace E] in
/-- On a closed interval of width at most `η`, the endpoint term
`b - inf I` is controlled by the variational supremum `sup_x (φ x - I x)` up to the same error `η`. -/
private theorem rightEndpoint_sub_sInf_preimageIcc_le_sourceSup_add
    (I : E → ENNReal) (φ : E → ℝ) (a b η : ℝ)
    (hwidth : b - a ≤ η) :
    ((b : EReal) - sInf ((fun x ↦ (I x : EReal)) '' (φ ⁻¹' Set.Icc a b))) ≤
      sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal))) + η := by
  let S : EReal := sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal)))
  let T : Set EReal := (fun x ↦ (I x : EReal)) '' (φ ⁻¹' Set.Icc a b)
  have hsInf_nonbot : sInf T ≠ ⊥ := by
    -- Proof comment: the infimum of nonnegative `EReal` values cannot be `⊥`.
    have hnonneg : (0 : EReal) ≤ sInf T := by
      refine le_sInf ?_
      intro y hy
      rcases hy with ⟨x, -, rfl⟩
      exact EReal.coe_ennreal_nonneg (I x)
    intro hs
    simp [hs] at hnonneg
  by_cases hsInf_top : sInf T = ⊤
  · -- Proof comment: if the interval preimage only contributes `⊤`-rate values, the target is
    -- immediate because the left-hand side is `⊥`.
    change (b : EReal) - sInf T ≤ S + η
    rw [hsInf_top, EReal.sub_top]
    exact bot_le
  have hLower : ((b : EReal) - (S + η)) ≤ sInf T := by
    -- Proof comment: show that every rate value above the interval is at least `b - (S + η)`.
    refine le_sInf ?_
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxIcc : a ≤ φ x ∧ φ x ≤ b := by
      simpa [Set.mem_preimage, Set.mem_Icc] using hx
    by_cases hIx_top : (I x : EReal) = ⊤
    · simp [hIx_top]
    have hIx_bot : (I x : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot (I x)
    have hb_le : (b : EReal) ≤ (φ x : EReal) + η := by
      have hreal : b ≤ φ x + η := by
        linarith [hxIcc.1, hwidth]
      exact_mod_cast hreal
    have hpoint : (b : EReal) - (I x : EReal) ≤ S + η := by
      calc
        (b : EReal) - (I x : EReal) ≤ (((φ x : EReal) + η) - (I x : EReal)) := by
          exact EReal.sub_le_sub hb_le le_rfl
        _ = (((φ x : EReal) - (I x : EReal)) + η) := by
          simp [sub_eq_add_neg, add_left_comm, add_comm]
        _ ≤ S + η := by
          gcongr
          exact le_sSup ⟨x, rfl⟩
    have hAdd : (b : EReal) ≤ (S + η) + (I x : EReal) := by
      exact (EReal.sub_le_iff_le_add (.inl hIx_bot) (.inl hIx_top)).1 hpoint
    exact EReal.sub_le_of_le_add' (by simpa [add_assoc, add_left_comm, add_comm] using hAdd)
  have hAdd : (b : EReal) ≤ sInf T + (S + η) := by
    exact (EReal.sub_le_iff_le_add (.inr hsInf_top) (.inr hsInf_nonbot)).1 hLower
  -- Proof comment: rewrite the lower-bound form back into the endpoint-minus-infimum estimate.
  exact EReal.sub_le_of_le_add' (by simpa [add_assoc, add_left_comm, add_comm] using hAdd)

/-- The pushforward Laplace integral on a single closed interval is
bounded by the variational supremum `sup_x (φ x - I x)` plus the interval width error. -/
private theorem pushforwardIntervalLaplaceLimsup_le_sourceSup_add
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) {φ : E → ℝ} (hφ : Continuous φ)
    (hLDP : HasLargeDeviationsPrinciple μ I)
    {a b η : ℝ} (hwidth : b - a ≤ η) :
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b))))
        positiveParameterFilter ≤
      sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal))) + η := by
  let ν : PositiveProbabilityFamily ℝ :=
    fun ε ↦ ProbabilityMeasure.mapAEMeasurable (μ ε) hφ.measurable.aemeasurable
  let g : PositiveParameter → EReal :=
    scaledLogMassAlong (fun ε ↦ (ν ε : Measure ℝ)) id (Set.Icc a b)
  have hPointwise :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b))) ≤
          (b : EReal) + g ε := by
    intro ε
    -- Proof comment: on `Set.Icc a b`, the pushforward integrand is bounded above by `exp (b / ε)`.
    simpa [ν, g] using
      (upperControlOnSet_laplaceExponent_le
        (μ := ν) (φ := fun t : ℝ ↦ t) measurableSet_Icc
        (c := b) (fun t ht ↦ ht.2) ε)
  have hPointwiseLimsup :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) *
              ENNReal.log
                (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                  ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b))))
          positiveParameterFilter ≤
        Filter.limsup (fun ε : PositiveParameter ↦ (b : EReal) + g ε) positiveParameterFilter := by
    exact Filter.limsup_le_limsup (Eventually.of_forall hPointwise)
  have hAddLimsup :
      Filter.limsup (fun ε : PositiveParameter ↦ (b : EReal) + g ε) positiveParameterFilter ≤
        (b : EReal) + Filter.limsup g positiveParameterFilter := by
    -- Proof comment: separate the fixed endpoint contribution `b` from the scaled logarithmic mass.
    simpa only [Filter.limsup_const, Pi.add_def] using
      (EReal.limsup_add_le
        (u := fun _ : PositiveParameter ↦ (b : EReal))
        (v := g) (f := positiveParameterFilter)
        (Or.inl (by simp)) (Or.inl (by simp)))
  have hClosed :
      Filter.limsup g positiveParameterFilter ≤
        -sInf ((fun x ↦ (I x : EReal)) '' (φ ⁻¹' Set.Icc a b)) := by
    -- Proof comment: transfer the LDP closed upper bound to the pushforward family on `Set.Icc a b`.
    simpa [ν, g] using
      (pushforwardClosedUpperBound_preimageInf
        (μ := μ) (I := I) (φ := φ) hφ hLDP (C := Set.Icc a b) isClosed_Icc)
  calc
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b))))
        positiveParameterFilter
      ≤ Filter.limsup (fun ε : PositiveParameter ↦ (b : EReal) + g ε) positiveParameterFilter :=
        hPointwiseLimsup
    _ ≤ (b : EReal) + Filter.limsup g positiveParameterFilter := hAddLimsup
    _ ≤ (b : EReal) + (-sInf ((fun x ↦ (I x : EReal)) '' (φ ⁻¹' Set.Icc a b))) := by
      gcongr
    _ = (b : EReal) - sInf ((fun x ↦ (I x : EReal)) '' (φ ⁻¹' Set.Icc a b)) := by
      rw [sub_eq_add_neg]
    _ ≤ sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal))) + η :=
      rightEndpoint_sub_sInf_preimageIcc_le_sourceSup_add (I := I) (φ := φ) a b η hwidth

/-- After transporting to the right-neighborhood filter at `0`, the
finite-sum limsup of scaled logarithmic terms is controlled by the finite supremum of the
individual limsups. -/
private theorem scaledLogFinsetSumLimsup_le_iSup {ι : Type*}
    (s : Finset ι) (u : ι → PositiveParameter → ℝ≥0∞) :
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun i ↦ u i ε))
        positiveParameterFilter ≤
      ⨆ i ∈ s,
        Filter.limsup
          (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (u i ε))
          positiveParameterFilter := by
  let uReal : ι → ℝ → ℝ≥0∞ :=
    fun i ε ↦ if hε : 0 < ε then u i ⟨ε, hε⟩ else 0
  have hMain :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun i ↦ u i ε))
          positiveParameterFilter =
        ENNReal.smallNoiseExpGrowthSup (fun ε : ℝ ↦ s.sum fun i ↦ uReal i ε) := by
    -- Proof comment: rewrite the positive-parameter family as a composition with the coercion and
    -- then transport once to `𝓝[>] (0 : ℝ)`.
    rw [show
        (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun i ↦ u i ε)) =
          (fun ε : ℝ ↦ ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun i ↦ uReal i ε)) ∘
            ((↑) : PositiveParameter → ℝ) by
          funext ε
          simpa [uReal, show (0 : ℝ) < (ε : ℝ) from ε.2]]
    rw [Filter.limsup_comp, positiveParameterFilter_map_coe, ENNReal.smallNoiseExpGrowthSup_def]
  have hSingle :
      ∀ i,
        Filter.limsup
            (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (u i ε))
            positiveParameterFilter =
          ENNReal.smallNoiseExpGrowthSup (uReal i) := by
    intro i
    -- Proof comment: each summand is transported through the same coercion bridge.
    rw [show
        (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (u i ε)) =
          (fun ε : ℝ ↦ ((ε : ℝ) : EReal) * ENNReal.log (uReal i ε)) ∘
            ((↑) : PositiveParameter → ℝ) by
          funext ε
          simpa [uReal, show (0 : ℝ) < (ε : ℝ) from ε.2]]
    rw [Filter.limsup_comp, positiveParameterFilter_map_coe, ENNReal.smallNoiseExpGrowthSup_def]
  have hEq :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun i ↦ u i ε))
          positiveParameterFilter =
        ⨆ i ∈ s,
          Filter.limsup
            (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (u i ε))
            positiveParameterFilter := by
  -- Proof comment: the real-parameter owner `ENNReal.smallNoiseExpGrowthSup_sum` supplies the
  -- finite aggregation identity once the filter transport is in place.
    calc
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun i ↦ u i ε))
          positiveParameterFilter
        = ENNReal.smallNoiseExpGrowthSup (fun ε : ℝ ↦ s.sum fun i ↦ uReal i ε) := hMain
      _ = ⨆ i ∈ s, ENNReal.smallNoiseExpGrowthSup (uReal i) := by
        rw [show (fun ε : ℝ ↦ s.sum (fun i ↦ uReal i ε)) = s.sum uReal by
              funext ε
              simp]
        simpa using ENNReal.smallNoiseExpGrowthSup_sum uReal s
      _ = ⨆ i ∈ s,
            Filter.limsup
              (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (u i ε))
              positiveParameterFilter := by
        simp [hSingle]
  exact hEq.le

/-- Compactness of `Set.Icc a b` provides a finite cover by closed
intervals of width at most `η`. -/
private theorem existsIccCoverWithWidth
    (a b η : ℝ) (_hab : a ≤ b) (hη : 0 < η) :
    ∃ s : Finset ℝ,
      Set.Icc a b ⊆ ⋃ c ∈ (s : Set ℝ), Set.Icc (c - η / 2) (c + η / 2) ∧
      ∀ c ∈ s, (c + η / 2) - (c - η / 2) ≤ η := by
  classical
  have hOpenCover : Set.Icc a b ⊆ ⋃ c ∈ Set.Icc a b, Set.Ioo (c - η / 2) (c + η / 2) := by
    intro x hx
    refine Set.mem_iUnion.2 ?_
    refine ⟨x, Set.mem_iUnion.2 ?_⟩
    refine ⟨hx, ?_⟩
    constructor <;> linarith
  obtain ⟨t, htSubset, htFinite, htCover⟩ :
      ∃ t : Set ℝ, t ⊆ Set.Icc a b ∧ t.Finite ∧
        Set.Icc a b ⊆ ⋃ c ∈ t, Set.Ioo (c - η / 2) (c + η / 2) := by
    exact isCompact_Icc.elim_finite_subcover_image (fun c _hc ↦ isOpen_Ioo) hOpenCover
  refine ⟨htFinite.toFinset, ?_, ?_⟩
  · intro x hx
    have hxOpen : x ∈ ⋃ c ∈ t, Set.Ioo (c - η / 2) (c + η / 2) := htCover hx
    have hxClosed : x ∈ ⋃ c ∈ t, Set.Icc (c - η / 2) (c + η / 2) := by
      rcases Set.mem_iUnion.1 hxOpen with ⟨c, hxc⟩
      rcases Set.mem_iUnion.1 hxc with ⟨hc, hmem⟩
      refine Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hc, ?_⟩⟩
      exact ⟨hmem.1.le, hmem.2.le⟩
    simpa [Set.Finite.mem_toFinset] using hxClosed
  · intro c hc
    have hWidth : (c + η / 2) - (c - η / 2) = η := by
      ring
    simpa [hWidth]

/-- A finite closed-interval cover of `Set.Icc a b` dominates the
restricted pushforward Laplace integral by the sum of the piecewise integrals. -/
private theorem pushforwardIccLIntegral_le_sum_cover
    (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (a b η : ℝ) (s : Finset ℝ)
    (hcover : Set.Icc a b ⊆ ⋃ c ∈ (s : Set ℝ), Set.Icc (c - η / 2) (c + η / 2)) :
    ∫⁻ t, (Set.Icc a b).indicator f t ∂ν ≤
      s.sum fun c ↦ ∫⁻ t, (Set.Icc (c - η / 2) (c + η / 2)).indicator f t ∂ν := by
  classical
  have hPointwise :
      (fun t ↦ (Set.Icc a b).indicator f t) ≤
        fun t ↦ s.sum fun c ↦ (Set.Icc (c - η / 2) (c + η / 2)).indicator f t := by
    intro t
    by_cases ht : t ∈ Set.Icc a b
    · rcases Set.mem_iUnion.1 (hcover ht) with ⟨c, htc⟩
      rcases Set.mem_iUnion.1 htc with ⟨hc, hmem⟩
      calc
        (Set.Icc a b).indicator f t = f t := by
          simp [ht]
        _ = (Set.Icc (c - η / 2) (c + η / 2)).indicator f t := by
          simp [hmem]
        _ ≤ s.sum fun c' ↦ (Set.Icc (c' - η / 2) (c' + η / 2)).indicator f t := by
          exact Finset.single_le_sum
            (f := fun c' : ℝ ↦ (Set.Icc (c' - η / 2) (c' + η / 2)).indicator f t)
            (by intro c' hc'; exact bot_le) hc
    · simp [ht]
  calc
    ∫⁻ t, (Set.Icc a b).indicator f t ∂ν ≤
        ∫⁻ t, s.sum fun c ↦ (Set.Icc (c - η / 2) (c + η / 2)).indicator f t ∂ν := by
          exact lintegral_mono hPointwise
    _ = s.sum fun c ↦ ∫⁻ t, (Set.Icc (c - η / 2) (c + η / 2)).indicator f t ∂ν := by
      rw [MeasureTheory.lintegral_finsetSum]
      intro c hc
      exact hf.indicator measurableSet_Icc

/-- The pushforward Laplace exponent on a bounded interval is at most
the variational supremum `sup_x (φ x - I x)` up to the prescribed width error `η`. -/
private theorem pushforwardCompactIntervalLimsup_le_sourceSup_add
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) {φ : E → ℝ} (hφ : Continuous φ)
    (hLDP : HasLargeDeviationsPrinciple μ I)
    {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b))))
        positiveParameterFilter ≤
      sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal))) + η := by
  classical
  obtain ⟨s, hcover, hwidth⟩ := existsIccCoverWithWidth a b η hab hη
  let piece : ℝ → PositiveParameter → ℝ≥0∞ := fun c ε ↦
    ∫⁻ t,
      (Set.Icc (c - η / 2) (c + η / 2)).indicator
        (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t / (ε : ℝ)))) t
      ∂(Measure.map φ (μ ε : Measure E))
  have hIntegralBound :
      ∀ ε : PositiveParameter,
        ∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
            ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b)) ≤
          s.sum fun c ↦ piece c ε := by
    intro ε
    calc
      ∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
          ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b))
        =
          ∫⁻ t,
            (Set.Icc a b).indicator
              (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t / (ε : ℝ)))) t
            ∂(Measure.map φ (μ ε : Measure E)) := by
              rw [← MeasureTheory.lintegral_indicator measurableSet_Icc]
      _ ≤ s.sum fun c ↦ piece c ε := by
            simpa [piece] using
              (pushforwardIccLIntegral_le_sum_cover
                (ν := Measure.map φ (μ ε : Measure E))
                (f := fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t / (ε : ℝ))))
                (by fun_prop) a b η s hcover)
  have hPointwiseLog :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b))) ≤
          ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun c ↦ piece c ε) := by
    intro ε
    have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
      exact_mod_cast le_of_lt ε.2
    exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log (hIntegralBound ε)) hε
  have hPiece :
      ∀ c ∈ s,
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (piece c ε))
            positiveParameterFilter ≤
          sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal))) + η := by
    intro c hc
    -- Proof comment: each cover piece has width at most `η`, so the previously proved
    -- one-interval pushforward bound applies directly.
    simpa [piece, MeasureTheory.lintegral_indicator measurableSet_Icc] using
      (pushforwardIntervalLaplaceLimsup_le_sourceSup_add
        (μ := μ) (I := I) (φ := φ) hφ hLDP
        (a := c - η / 2) (b := c + η / 2) (η := η) (hwidth c hc))
  calc
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc a b))))
        positiveParameterFilter
      ≤
        Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun c ↦ piece c ε))
          positiveParameterFilter := by
            exact Filter.limsup_le_limsup (Eventually.of_forall hPointwiseLog)
    _ ≤
        ⨆ c ∈ s,
          Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (piece c ε))
            positiveParameterFilter :=
      scaledLogFinsetSumLimsup_le_iSup (s := s) (u := piece)
    _ ≤ sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal))) + η := by
      refine iSup_le ?_
      intro c
      refine iSup_le ?_
      intro hc
      exact hPiece c hc

/-- The pushforward Laplace exponent over the deterministic left tail
`(-∞, -R]` is bounded by `-R`, because the remaining logarithmic mass is nonpositive. -/
private theorem leftTailPushforwardLimsup_le
    (μ : PositiveProbabilityFamily E) {φ : E → ℝ} (hφ : Measurable φ) (R : ℝ) :
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Iic (-R)))))
        positiveParameterFilter ≤
      (-R : EReal) := by
  let ν : PositiveProbabilityFamily ℝ :=
    fun ε ↦ ProbabilityMeasure.mapAEMeasurable (μ ε) hφ.aemeasurable
  have hPointwise :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Iic (-R)))) ≤
          (-R : EReal) + scaledLogMassAlong (fun ε ↦ (ν ε : Measure ℝ)) id (Set.Iic (-R)) ε := by
    intro ε
    -- Proof comment: on the set `(-∞, -R]`, the exponent is pointwise bounded above by `-R / ε`.
    simpa [ν] using
      (upperControlOnSet_laplaceExponent_le
        (μ := ν) (φ := fun t : ℝ ↦ t) measurableSet_Iic
        (c := -R) (fun t ht ↦ ht) ε)
  have hPointwise_le :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Iic (-R)))) ≤
          (-R : EReal) := by
    intro ε
    calc
      ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
              ((Measure.map φ (μ ε : Measure E)).restrict (Set.Iic (-R))))
        ≤ (-R : EReal) + scaledLogMassAlong (fun ε ↦ (ν ε : Measure ℝ)) id (Set.Iic (-R)) ε :=
          hPointwise ε
      _ ≤ (-R : EReal) + 0 := by
        gcongr
        exact scaledLogMassAlong_nonpos_of_probability (μ := ν) ε
      _ = (-R : EReal) := by simp
  -- Proof comment: a pointwise bound by the constant `-R` immediately transfers to the limsup.
  calc
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
                ((Measure.map φ (μ ε : Measure E)).restrict (Set.Iic (-R)))))
        positiveParameterFilter
      ≤ Filter.limsup (fun _ : PositiveParameter ↦ (-R : EReal)) positiveParameterFilter := by
          exact Filter.limsup_le_limsup (Eventually.of_forall hPointwise_le)
    _ = (-R : EReal) := by simp

/-- The pointwise open-neighborhood lower bounds assemble to the global
lower bound `sup_x (φ x - I x) ≤ liminf ε log ∫ exp (φ / ε) dμ_ε`. -/
private theorem sourceSup_le_liminf_laplaceExponent
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hLDP : HasLargeDeviationsPrinciple μ I) (hφ : Continuous φ) :
    sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal))) ≤
      Filter.liminf
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε))
        positiveParameterFilter := by
  refine sSup_le ?_
  rintro z ⟨x, rfl⟩
  -- Proof comment: approximate `φ x - I x` from below by real thresholds and apply the local open
  -- lower bound on a neighborhood where `φ` stays above the chosen threshold.
  refine (EReal.ge_of_forall_gt_iff_ge).1 ?_
  intro y hy
  by_cases hIx_top : I x = ⊤
  · exfalso
    simp [hIx_top] at hy
  let ix : ℝ := (I x).toReal
  have hIxEReal : ((I x : ENNReal) : EReal) = (ix : EReal) := by
    simp [ix, EReal.coe_ennreal_toReal, hIx_top]
  have hy' : (y : EReal) < (φ x : EReal) - (ix : EReal) := by
    simpa [hIxEReal] using hy
  have hyReal : y + ix < φ x := by
    have hyEReal : (y : EReal) + (ix : EReal) < (φ x : EReal) := EReal.add_lt_of_lt_sub hy'
    exact_mod_cast hyEReal
  let δ : ℝ := φ x - (y + ix)
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  obtain ⟨U, hU, hxU, hLower⟩ :=
    exists_openLowerControlNeighborhood (hφ := hφ) (x := x) (δ := δ) hδ
  have hLocal :
      (((φ x - δ : ℝ) : EReal) - (I x : EReal)) ≤
        Filter.liminf
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε))
          positiveParameterFilter := by
    -- Proof comment: once the neighborhood keeps `φ` above `φ x - δ`, the LDP lower bound gives
    -- the corresponding liminf estimate.
    simpa using
      (laplaceLiminfLowerBound_of_openLowerControl
        (μ := μ) (I := I) (φ := φ) hLDP (x := x) (U := U) hU hxU
        (c := φ x - δ) hLower)
  have hδeq : φ x - δ = y + ix := by
    dsimp [δ]
    linarith
  calc
    (y : EReal) = ((y : EReal) + (ix : EReal)) - (ix : EReal) := by
      symm
      simpa [add_comm] using (EReal.add_sub_cancel_right (a := (y : EReal)) (b := ix))
    _ = (((φ x - δ : ℝ) : EReal) - (I x : EReal)) := by
      rw [hδeq, hIxEReal]
      simp
    _ ≤ Filter.liminf
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε))
          positiveParameterFilter := hLocal

set_option linter.unusedVariables false in
/-- Varadhan's lemma. If `I` is a good rate function,
`μ_ε` satisfies the large deviations principle with rate function `I`, `φ` is
continuous, and the infimum over positive cutoffs of the scaled logarithmic upper-tail
limsups is bottom, then the scaled logarithmic exponential integral converges in `EReal` to
`sup_x (φ x - I x)` as the positive scale tends to zero. -/
theorem varadhan_lemma
    [TopologicalSpace E]
    [BorelSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hI_good : IsGoodRateFunction I)
    (hLDP : HasLargeDeviationsPrinciple μ I)
    (hφ : Continuous φ)
    (h_tail :
      sInf (Set.range fun M : {M : ℝ // 0 < M} ↦
        Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M.1 ε))
          positiveParameterFilter) = ⊥) :
    Tendsto
      (fun ε : PositiveParameter ↦
        ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε))
      positiveParameterFilter
      (𝓝 (sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal))))) := by
  let S : EReal := sSup (Set.range fun x : E ↦ ((φ x : EReal) - (I x : EReal)))
  let laplaceExponent : PositiveParameter → EReal := fun ε ↦
    ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε)
  have hLowerSup : S ≤ Filter.liminf laplaceExponent positiveParameterFilter := by
    -- Proof comment: the global lower bound is already reduced to the pointwise open-neighborhood
    -- lower estimates established above.
    simpa [S, laplaceExponent] using
      (sourceSup_le_liminf_laplaceExponent
        (μ := μ) (I := I) (φ := φ) hLDP hφ)
  have hCutoffSplit :
      ∀ M : ℝ, ∀ ε : PositiveParameter,
        varadhanLaplaceFunctional μ φ ε =
          ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict {x | φ x < M}) +
            varadhanTailLaplaceFunctional μ φ M ε := by
    intro M ε
    -- Proof comment: the Laplace integral is already decomposed into the bounded part and the
    -- tail part needed for the upper-bound route.
    simpa using varadhanLaplaceFunctional_splitAt (μ := μ) (φ := φ) hφ M ε
  have hUpperSup : Filter.limsup laplaceExponent positiveParameterFilter ≤ S := by
    -- Proof comment: compare the full Laplace exponent with an arbitrary real level `y > S`,
    -- then split the pushforward integral into the left tail, the bounded middle interval, and
    -- the upper tail selected from `h_tail`.
    refine (EReal.le_of_forall_lt_iff_le (x := S)
      (y := Filter.limsup laplaceExponent positiveParameterFilter)).1 ?_
    intro y hSy
    obtain ⟨η, hη, hSη_lt⟩ : ∃ η : ℝ, 0 < η ∧ S + η < y := by
      by_cases hSbot : S = ⊥
      · refine ⟨1, zero_lt_one, ?_⟩
        simpa [hSbot] using (EReal.bot_lt_coe y)
      · have hStop : S ≠ ⊤ := by
          intro hStop
          simpa [hStop] using hSy
        let η : ℝ := (y - S.toReal) / 2
        have hStoReal_lt : S.toReal < y := by
          have hSy' : ((S.toReal : ℝ) : EReal) < y := by
            simpa [EReal.coe_toReal hStop hSbot] using hSy
          exact EReal.coe_lt_coe_iff.1 hSy'
        have hη : 0 < η := by
          dsimp [η]
          linarith
        have hSη_lt : S + η < y := by
          rw [← EReal.coe_toReal hStop hSbot, ← EReal.coe_add]
          dsimp [η]
          exact_mod_cast (by linarith : S.toReal + (y - S.toReal) / 2 < y)
        exact ⟨η, hη, hSη_lt⟩
    obtain ⟨M, hTailM⟩ :
        ∃ M : {M : ℝ // 0 < M},
          Filter.limsup
              (fun ε : PositiveParameter ↦
                ((ε : ℝ) : EReal) *
                  ENNReal.log (varadhanTailLaplaceFunctional μ φ M.1 ε))
              positiveParameterFilter < y := by
      by_contra hM
      push Not at hM
      have hyInf :
          (y : EReal) ≤
            sInf
              (Set.range fun M : {M : ℝ // 0 < M} ↦
                Filter.limsup
                  (fun ε : PositiveParameter ↦
                    ((ε : ℝ) : EReal) *
                      ENNReal.log (varadhanTailLaplaceFunctional μ φ M.1 ε))
                  positiveParameterFilter) := by
        refine le_sInf ?_
        rintro z ⟨M, rfl⟩
        exact hM M
      simpa [h_tail] using hyInf
    let R : ℝ := max 1 (-y + 1)
    have hRpos : 0 < R := by
      exact lt_of_lt_of_le zero_lt_one (by
        dsimp [R]
        exact le_max_left 1 (-y + 1))
    have hLeftLevel : (-R : EReal) < y := by
      have hRLower : -y + 1 ≤ R := by
        dsimp [R]
        exact le_max_right 1 (-y + 1)
      have hLeftLevelReal : -R < y := by
        linarith
      exact_mod_cast hLeftLevelReal
    have hMidOrder : -R ≤ M.1 := by
      linarith [hRpos, M.2]
    let part : Fin 3 → PositiveParameter → ℝ≥0∞ := fun i ε =>
      match i with
      | 0 =>
          ∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
            ((Measure.map φ (μ ε : Measure E)).restrict (Set.Iic (-R)))
      | 1 =>
          ∫⁻ t, ENNReal.ofReal (Real.exp (t / (ε : ℝ))) ∂
            ((Measure.map φ (μ ε : Measure E)).restrict (Set.Icc (-R) M.1))
      | _ =>
          ∫⁻ t,
            (Set.Ici M.1).indicator
              (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (t / (ε : ℝ)))) t
            ∂(Measure.map φ (μ ε : Measure E))
    have hIntegralBound :
        ∀ ε : PositiveParameter,
          varadhanLaplaceFunctional μ φ ε ≤ Finset.univ.sum fun i : Fin 3 ↦ part i ε := by
      intro ε
      let ν : Measure ℝ := Measure.map φ (μ ε : Measure E)
      let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (t / (ε : ℝ)))
      let leftInd : ℝ → ℝ≥0∞ := (Set.Iic (-R)).indicator f
      let middleInd : ℝ → ℝ≥0∞ := (Set.Icc (-R) M.1).indicator f
      let tailInd : ℝ → ℝ≥0∞ := (Set.Ici M.1).indicator f
      have hf : Measurable f := by
        fun_prop
      have hPointwise :
          ∀ t : ℝ, f t ≤ leftInd t + middleInd t + tailInd t := by
        intro t
        by_cases htLeft : t ≤ -R
        · calc
            f t = leftInd t := by
              simp [leftInd, f, htLeft]
            _ ≤ leftInd t + middleInd t := by
              exact le_add_of_nonneg_right bot_le
            _ ≤ leftInd t + middleInd t + tailInd t := by
              exact le_add_of_nonneg_right bot_le
        · by_cases htMiddle : t ≤ M.1
          · have htIcc : t ∈ Set.Icc (-R) M.1 := by
              exact ⟨(lt_of_not_ge htLeft).le, htMiddle⟩
            calc
              f t = middleInd t := by
                simp [middleInd, f, htIcc]
              _ ≤ leftInd t + middleInd t := by
                exact le_add_of_nonneg_left bot_le
              _ ≤ leftInd t + middleInd t + tailInd t := by
                exact le_add_of_nonneg_right bot_le
          · have htTail : t ∈ Set.Ici M.1 := le_of_not_ge htMiddle
            calc
              f t = tailInd t := by
                simp [tailInd, f, htTail]
              _ ≤ leftInd t + middleInd t + tailInd t := by
                have hstep : tailInd t ≤ middleInd t + tailInd t := by
                  exact le_add_of_nonneg_left bot_le
                have hstep' : middleInd t + tailInd t ≤ leftInd t + middleInd t + tailInd t := by
                  simpa [add_assoc] using
                    (le_add_of_nonneg_left (show 0 ≤ leftInd t by exact bot_le) :
                      middleInd t + tailInd t ≤ leftInd t + (middleInd t + tailInd t))
                exact le_trans hstep hstep'
      calc
        varadhanLaplaceFunctional μ φ ε = ∫⁻ t, f t ∂ν := by
          simpa [ν, f] using pushforwardLaplaceFunctional_eq (μ := μ) (φ := φ) hφ.measurable ε
        _ ≤ ∫⁻ t, leftInd t + middleInd t + tailInd t ∂ν := by
          exact lintegral_mono hPointwise
        _ = (∫⁻ t, leftInd t + middleInd t ∂ν) + ∫⁻ t, tailInd t ∂ν := by
          rw [MeasureTheory.lintegral_add_right]
          exact hf.indicator measurableSet_Ici
        _ = ((∫⁻ t, leftInd t ∂ν) + ∫⁻ t, middleInd t ∂ν) + ∫⁻ t, tailInd t ∂ν := by
          congr 1
          rw [MeasureTheory.lintegral_add_right]
          exact hf.indicator measurableSet_Icc
        _ = (∫⁻ t, leftInd t ∂ν) + (∫⁻ t, middleInd t ∂ν) + ∫⁻ t, tailInd t ∂ν := by
          simp [add_assoc]
        _ = part 0 ε + part 1 ε + part 2 ε := by
          simp [part, ν, f, leftInd, middleInd, tailInd, MeasureTheory.lintegral_indicator,
            add_assoc]
        _ = Finset.univ.sum fun i : Fin 3 ↦ part i ε := by
          simp [part, Fin.sum_univ_three]
    have hPointwiseLog :
        ∀ ε : PositiveParameter,
          laplaceExponent ε ≤
            ((ε : ℝ) : EReal) *
              ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε) := by
      intro ε
      have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
        exact_mod_cast le_of_lt ε.2
      simpa [laplaceExponent] using
        (mul_le_mul_of_nonneg_left (ENNReal.log_le_log (hIntegralBound ε)) hε)
    have hPart0 :
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (part 0 ε))
            positiveParameterFilter ≤
          (-R : EReal) := by
      simpa [part] using
        (leftTailPushforwardLimsup_le (μ := μ) (φ := φ) hφ.measurable R)
    have hPart1 :
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (part 1 ε))
            positiveParameterFilter ≤
          S + η := by
      simpa [S, part] using
        (pushforwardCompactIntervalLimsup_le_sourceSup_add
          (μ := μ) (I := I) (φ := φ) hφ hLDP
          (a := -R) (b := M.1) (η := η) hMidOrder hη)
    have hPart2 :
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (part 2 ε))
            positiveParameterFilter < y := by
      have hTailEq :
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (part 2 ε)) =
            fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M.1 ε) := by
        funext ε
        simp [part, pushforwardTailLaplaceFunctional_eq
          (μ := μ) (φ := φ) hφ.measurable M.1 ε]
      rw [hTailEq]
      exact hTailM
    have hSumBound :
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) *
                ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
            positiveParameterFilter ≤
          y := by
      calc
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) *
                ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
            positiveParameterFilter
          ≤
            ⨆ i ∈ (Finset.univ : Finset (Fin 3)),
              Filter.limsup
                (fun ε : PositiveParameter ↦
                  ((ε : ℝ) : EReal) * ENNReal.log (part i ε))
                positiveParameterFilter :=
          scaledLogFinsetSumLimsup_le_iSup (s := Finset.univ) (u := part)
        _ ≤ y := by
          refine iSup_le ?_
          intro i
          refine iSup_le ?_
          intro hi
          fin_cases i
          · exact hPart0.trans hLeftLevel.le
          · exact hPart1.trans hSη_lt.le
          · exact hPart2.le
    calc
      Filter.limsup laplaceExponent positiveParameterFilter
        ≤
          Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) *
                ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
            positiveParameterFilter := by
              exact Filter.limsup_le_limsup (Eventually.of_forall hPointwiseLog)
      _ ≤ y := hSumBound
  exact tendsto_of_le_liminf_of_limsup_le hLowerSup hUpperSup

/-- Inside an open set `U`, continuity gives a smaller open neighborhood
on which `φ` stays above the chosen lower threshold `φ x - δ`. -/
private theorem exists_openLowerControlNeighborhoodWithin
    {E : Type u} [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) {x : E} {U : Set E} (hU : IsOpen U) (hxU : x ∈ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, φ x - δ ≤ φ y := by
  refine ⟨U ∩ φ ⁻¹' Set.Ioi (φ x - δ), hU.inter (hφ.isOpen_preimage _ isOpen_Ioi), ?_, ?_, ?_⟩
  · -- Proof comment: `x` stays in the original open set and also satisfies the strict lower
    -- control `φ x > φ x - δ`.
    refine ⟨hxU, ?_⟩
    simp [sub_lt_self_iff, hδ]
  · -- Proof comment: the refined neighborhood is built inside `U`.
    intro y hy
    exact hy.1
  · -- Proof comment: membership in the `Ioi` preimage is exactly the desired lower bound.
    intro y hy
    exact le_of_lt hy.2

/-- A pointwise lower control `c ≤ φ` on a set `U` gives the
corresponding lower bound for the restricted Laplace exponent over `U`. -/
private theorem lowerControlOnSet_le_restrictedLaplaceExponent
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ)
    (h_integrable :
      ∀ ε : PositiveParameter, Integrable (fun x ↦ Real.exp (φ x / (ε : ℝ))) (μ ε : Measure E))
    {U : Set E} {c : ℝ}
    (hLower : ∀ y ∈ U, c ≤ φ y) :
    ∀ ε : PositiveParameter,
      (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U ε ≤
        ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)) := by
  intro ε
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hPointwise :
      ∫⁻ y in U, ENNReal.ofReal (Real.exp (c / (ε : ℝ))) ∂(μ ε : Measure E) ≤
        ∫⁻ y in U, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂(μ ε : Measure E) := by
    -- Proof comment: inside `U`, the constant exponential `exp (c / ε)` is pointwise bounded by
    -- the actual integrand `exp (φ / ε)`.
    refine setLIntegral_mono_ae (((h_integrable ε).1.aemeasurable.ennreal_ofReal).restrict) ?_
    exact ae_of_all (μ ε : Measure E) fun y hyU ↦
      ENNReal.ofReal_le_ofReal <|
        Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right ε.2).2 (hLower y hyU))
  have hConst :
      ∫⁻ y in U, ENNReal.ofReal (Real.exp (c / (ε : ℝ))) ∂(μ ε : Measure E) =
        ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) U) := by
    -- Proof comment: the constant integrand over the restricted measure contributes its value
    -- times the restricted mass.
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hLog :
      ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) U)) ≤
        ENNReal.log
          (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)) := by
    exact ENNReal.log_le_log (hConst.symm ▸ hPointwise)
  have hMul :
      ((ε : ℝ) : EReal) * ENNReal.log
          (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) U)) ≤
        ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)) := by
    exact mul_le_mul_of_nonneg_left hLog hε
  have hcancelReal : (ε : ℝ) * (c / (ε : ℝ)) = c := by
    field_simp [show (ε : ℝ) ≠ 0 by exact ne_of_gt ε.2]
  have hFirstTerm :
      ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) = (c : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), ← EReal.coe_mul, Real.log_exp, hcancelReal]
  -- Proof comment: taking logarithms isolates the deterministic contribution `c`, leaving the
  -- scaled logarithmic mass of `U`.
  calc
    (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id U ε
      = (c : EReal) + ((ε : ℝ) : EReal) * ENNReal.log ((μ ε : Measure E) U) := by
          simp [scaledLogMassAlong_def]
    _ = ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) +
          ((ε : ℝ) : EReal) * ENNReal.log ((μ ε : Measure E) U) := by
            rw [hFirstTerm]
    _ = ((ε : ℝ) : EReal) *
          (ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) +
            ENNReal.log ((μ ε : Measure E) U)) := by
            rw [← EReal.left_distrib_of_nonneg_of_ne_top hε (by simp)]
    _ = ((ε : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) U)) := by
            rw [ENNReal.log_mul_add]
    _ ≤ ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)) :=
      hMul

/-- A pointwise upper control `φ ≤ c` on a set `A` bounds the
restricted Laplace exponent over `A` by `c` plus the scaled logarithmic mass of `A`. -/
private theorem restrictedLaplaceExponent_le_upperControlOnSet
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) {A : Set E} {c : ℝ}
    (hUpper : ∀ y ∈ A, φ y ≤ c) :
    ∀ ε : PositiveParameter,
      ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A)) ≤
        (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id A ε := by
  intro ε
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hPointwise :
      ∫⁻ y in A, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂(μ ε : Measure E) ≤
        ∫⁻ y in A, ENNReal.ofReal (Real.exp (c / (ε : ℝ))) ∂(μ ε : Measure E) := by
    -- Proof comment: on `A`, the exponential weight is bounded above by the constant
    -- `exp (c / ε)`.
    refine setLIntegral_mono_ae (measurable_const.aemeasurable.restrict) ?_
    exact ae_of_all (μ ε : Measure E) fun y hyA ↦
      ENNReal.ofReal_le_ofReal <|
        Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right ε.2).2 (hUpper y hyA))
  have hConst :
      ∫⁻ y in A, ENNReal.ofReal (Real.exp (c / (ε : ℝ))) ∂(μ ε : Measure E) =
        ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) A) := by
    -- Proof comment: the dominating constant integrates to its value times the mass of `A`.
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hLog :
      ENNReal.log
          (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A)) ≤
        ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) A)) := by
    exact hConst ▸ ENNReal.log_le_log hPointwise
  have hMul :
      ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A)) ≤
        ((ε : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) A)) := by
    exact mul_le_mul_of_nonneg_left hLog hε
  have hcancelReal : (ε : ℝ) * (c / (ε : ℝ)) = c := by
    field_simp [show (ε : ℝ) ≠ 0 by exact ne_of_gt ε.2]
  have hFirstTerm :
      ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) = (c : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), ← EReal.coe_mul, Real.log_exp, hcancelReal]
  -- Proof comment: after logarithms, the constant exponential contributes `c`, and the remaining
  -- factor is the scaled logarithmic mass of `A`.
  calc
    ((ε : ℝ) : EReal) *
        ENNReal.log
          (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict A))
      ≤ ((ε : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ))) * ((μ ε : Measure E) A)) :=
        hMul
    _ = ((ε : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (c / (ε : ℝ)))) +
          ((ε : ℝ) : EReal) * ENNReal.log ((μ ε : Measure E) A) := by
            rw [ENNReal.log_mul_add, EReal.left_distrib_of_nonneg_of_ne_top hε (by simp)]
    _ = (c : EReal) + ((ε : ℝ) : EReal) * ENNReal.log ((μ ε : Measure E) A) := by
          rw [hFirstTerm]
    _ = (c : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id A ε := by
          simp [scaledLogMassAlong_def]

/-- For a probability family satisfying an LDP with rate `I`, a continuous
potential with integrable exponential weights has restricted Laplace liminf on each open set
`U` at least `sup_{x ∈ U} (φ x - I x)`. -/
theorem sSup_sub_rate_le_liminf_restrictedLaplace
    [TopologicalSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hLDP : HasLargeDeviationsPrinciple μ I) (hφ : Continuous φ)
    (h_integrable :
      ∀ ε : PositiveParameter, Integrable (fun x ↦ Real.exp (φ x / (ε : ℝ))) (μ ε : Measure E))
    {U : Set E} (hU : IsOpen U) :
    sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' U)) ≤
      Filter.liminf
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)))
        positiveParameterFilter := by
  refine sSup_le ?_
  rintro z ⟨x, hxU, rfl⟩
  refine (EReal.ge_of_forall_gt_iff_ge).1 ?_
  intro y hy
  by_cases hIx_top : I x = ⊤
  · exfalso
    simp [hIx_top] at hy
  let ix : ℝ := (I x).toReal
  have hIxEReal : ((I x : ENNReal) : EReal) = (ix : EReal) := by
    simp [ix, EReal.coe_ennreal_toReal, hIx_top]
  have hy' : (y : EReal) < (φ x : EReal) - (ix : EReal) := by
    simpa [hIxEReal] using hy
  have hyReal : y + ix < φ x := by
    have hyEReal : (y : EReal) + (ix : EReal) < (φ x : EReal) := EReal.add_lt_of_lt_sub hy'
    exact_mod_cast hyEReal
  let δ : ℝ := φ x - (y + ix)
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  obtain ⟨V, hV, hxV, hVU, hLower⟩ :=
    exists_openLowerControlNeighborhoodWithin (hφ := hφ) (U := U) hU hxU (δ := δ) hδ
  have hLocalPointwise :
      ∀ ε : PositiveParameter,
        ((φ x - δ : ℝ) : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V ε ≤
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)) := by
    intro ε
    have hBase :
        ((φ x - δ : ℝ) : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V ε ≤
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict V)) := by
      -- Proof comment: the refined neighborhood `V` already carries the desired lower control.
      simpa using
        (lowerControlOnSet_le_restrictedLaplaceExponent
          (μ := μ) (φ := φ) h_integrable (U := V) (c := φ x - δ) hLower ε)
    have hIntegral :
        ∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict V) ≤
          ∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U) := by
      -- Proof comment: enlarging the restriction set from `V` to `U` can only increase the
      -- restricted integral.
      exact lintegral_mono' (Measure.restrict_mono hVU le_rfl) le_rfl
    have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
      exact_mod_cast le_of_lt ε.2
    calc
      ((φ x - δ : ℝ) : EReal) + scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V ε
        ≤ ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict V)) :=
          hBase
      _ ≤ ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)) := by
            exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hIntegral) hε
  have hOpenLower :
      -sInf ((fun y ↦ (I y : EReal)) '' V) ≤
        Filter.liminf (scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V)
          positiveParameterFilter := by
    -- Proof comment: the owner LDP applies to the open neighborhood `V`.
    simpa using hLDP.open_lower_bound (U := V) hV
  have hsInf_le :
      sInf ((fun y ↦ (I y : EReal)) '' V) ≤ (I x : EReal) := by
    -- Proof comment: `x` belongs to `V`, so its rate value bounds the infimum from above.
    exact sInf_le ⟨x, hxV, rfl⟩
  have hNeg :
      -(I x : EReal) ≤ -sInf ((fun y ↦ (I y : EReal)) '' V) := by
    exact EReal.neg_le_neg_iff.2 hsInf_le
  have hLiminfAdd :
      ((φ x - δ : ℝ) : EReal) +
          Filter.liminf (scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V)
            positiveParameterFilter ≤
        Filter.liminf
          (fun ε : PositiveParameter ↦
            ((φ x - δ : ℝ) : EReal) +
              scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V ε)
          positiveParameterFilter := by
    simpa only [Filter.liminf_const, Pi.add_def] using
      (EReal.le_liminf_add
        (u := fun _ : PositiveParameter ↦ ((φ x - δ : ℝ) : EReal))
        (v := scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V)
        (f := positiveParameterFilter))
  have hLiminfMono :
      Filter.liminf
          (fun ε : PositiveParameter ↦
            ((φ x - δ : ℝ) : EReal) +
              scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V ε)
          positiveParameterFilter ≤
        Filter.liminf
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) *
              ENNReal.log
                (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)))
          positiveParameterFilter := by
    exact Filter.liminf_le_liminf <| Eventually.of_forall hLocalPointwise
  have hδeq : φ x - δ = y + ix := by
    dsimp [δ]
    linarith
  -- Proof comment: add the open-set LDP lower bound on `V` to the deterministic contribution
  -- `φ x - δ`, then rewrite that contribution back to the chosen comparison level `y`.
  calc
    (y : EReal) = ((y : EReal) + (ix : EReal)) - (ix : EReal) := by
      symm
      simpa [add_comm] using (EReal.add_sub_cancel_right (a := (y : EReal)) (b := ix))
    _ = (((φ x - δ : ℝ) : EReal) - (I x : EReal)) := by
      rw [hδeq, hIxEReal]
      simp
    _ = ((φ x - δ : ℝ) : EReal) + (-(I x : EReal)) := by
      rw [sub_eq_add_neg]
    _ ≤ ((φ x - δ : ℝ) : EReal) + (-sInf ((fun y ↦ (I y : EReal)) '' V)) := by
      gcongr
    _ ≤ ((φ x - δ : ℝ) : EReal) +
          Filter.liminf (scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V)
            positiveParameterFilter := by
      gcongr
    _ ≤ Filter.liminf
          (fun ε : PositiveParameter ↦
            ((φ x - δ : ℝ) : EReal) +
              scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id V ε)
          positiveParameterFilter := hLiminfAdd
    _ ≤ Filter.liminf
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) *
              ENNReal.log
                (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict U)))
          positiveParameterFilter := hLiminfMono

/-- If `A` is covered by finitely many sets `B i`, then the restricted
measure on `A` is dominated by the finite sum of the corresponding restricted measures. -/
private theorem restrict_le_sum_restrict_of_subset_iUnion {ι : Type*}
    (ν : Measure E) (A : Set E) (s : Finset ι) (B : ι → Set E)
    (hA : A ⊆ ⋃ i ∈ (s : Set ι), B i) :
    ν.restrict A ≤ Finset.sum s (fun i ↦ ν.restrict (B i)) := by
  classical
  have hUnion :
      ∀ t : Finset ι,
        ν.restrict (⋃ i ∈ (t : Set ι), B i) ≤ Finset.sum t (fun i ↦ ν.restrict (B i)) := by
    intro t
    -- Proof comment: expand the finite union one set at a time and use the subadditivity of
    -- `restrict` under unions.
    induction t using Finset.induction_on with
    | empty =>
        simp
    | @insert i t hi ht =>
        calc
          ν.restrict (⋃ j ∈ ((insert i t : Finset ι) : Set ι), B j)
            = ν.restrict (B i ∪ ⋃ j ∈ (t : Set ι), B j) := by
                simp
          _ ≤ ν.restrict (B i) + ν.restrict (⋃ j ∈ (t : Set ι), B j) :=
            Measure.restrict_union_le (B i) (⋃ j ∈ (t : Set ι), B j)
          _ ≤ ν.restrict (B i) + Finset.sum t (fun j ↦ ν.restrict (B j)) := by
            gcongr
          _ = Finset.sum (insert i t) (fun j ↦ ν.restrict (B j)) := by
            simp [hi]
  -- Proof comment: first enlarge `A` to the covering union, then apply the finite-union
  -- domination `hUnion`.
  exact le_trans (Measure.restrict_mono hA le_rfl) (hUnion s)

/-- On a closed interval of width at most `η`, the endpoint term
`b - inf I` over `C ∩ φ ⁻¹' Set.Icc a b` is controlled by the source supremum on `C` up to `η`. -/
private theorem rightEndpoint_sub_sInf_interPreimageIcc_le_sourceSupOnClosed_add
    {E : Type u} (I : E → ENNReal) (φ : E → ℝ) (C : Set E) (a b η : ℝ)
    (hwidth : b - a ≤ η) :
    ((b : EReal) - sInf ((fun x ↦ (I x : EReal)) '' (C ∩ φ ⁻¹' Set.Icc a b))) ≤
      sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) + η := by
  let S : EReal := sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C))
  let T : Set EReal := (fun x ↦ (I x : EReal)) '' (C ∩ φ ⁻¹' Set.Icc a b)
  have hsInf_nonbot : sInf T ≠ ⊥ := by
    -- Proof comment: all rate values lie in `EReal≥0`, so the infimum cannot be `⊥`.
    have hnonneg : (0 : EReal) ≤ sInf T := by
      refine le_sInf ?_
      intro y hy
      rcases hy with ⟨x, -, rfl⟩
      exact EReal.coe_ennreal_nonneg (I x)
    intro hs
    simp [hs] at hnonneg
  by_cases hsInf_top : sInf T = ⊤
  · -- Proof comment: if all values in the interval piece are infinite, the left-hand side is
    -- already `⊥`.
    simp [T, hsInf_top]
  have hLower : ((b : EReal) - (S + η)) ≤ sInf T := by
    -- Proof comment: every `x` in the interval piece satisfies `φ x ≤ b` and
    -- `((φ x) - I x) ≤ sup_C (φ - I)`, so rearranging gives the desired endpoint estimate.
    refine le_sInf ?_
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxIcc : a ≤ φ x ∧ φ x ≤ b := by
      simpa [Set.mem_preimage, Set.mem_Icc] using hx.2
    by_cases hIx_top : (I x : EReal) = ⊤
    · simp [hIx_top]
    have hIx_bot : (I x : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot (I x)
    have hb_le : (b : EReal) ≤ (φ x : EReal) + η := by
      have hreal : b ≤ φ x + η := by
        linarith [hxIcc.1, hwidth]
      exact_mod_cast hreal
    have hpoint : (b : EReal) - (I x : EReal) ≤ S + η := by
      calc
        (b : EReal) - (I x : EReal) ≤ (((φ x : EReal) + η) - (I x : EReal)) := by
          exact EReal.sub_le_sub hb_le le_rfl
        _ = (((φ x : EReal) - (I x : EReal)) + η) := by
          simp [sub_eq_add_neg, add_left_comm, add_comm]
        _ ≤ S + η := by
          gcongr
          exact le_sSup ⟨x, hx.1, rfl⟩
    have hAdd : (b : EReal) ≤ (S + η) + (I x : EReal) := by
      exact (EReal.sub_le_iff_le_add (.inl hIx_bot) (.inl hIx_top)).1 hpoint
    exact EReal.sub_le_of_le_add' (by simpa [add_assoc, add_left_comm, add_comm] using hAdd)
  have hAdd : (b : EReal) ≤ sInf T + (S + η) := by
    exact (EReal.sub_le_iff_le_add (.inr hsInf_top) (.inr hsInf_nonbot)).1 hLower
  -- Proof comment: convert the lower-bound form back into the endpoint-minus-infimum estimate.
  exact EReal.sub_le_of_le_add' (by simpa [add_assoc, add_left_comm, add_comm] using hAdd)

/-- A single closed slice `C ∩ φ ⁻¹' Set.Icc a b` contributes at most
the source supremum on `C` plus the slice width error `η`. -/
private theorem restrictedIccSliceLimsup_le_sourceSupOnClosed_add
    [TopologicalSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hLDP : HasLargeDeviationsPrinciple μ I) (hφ : Continuous φ)
    {C : Set E} (hC : IsClosed C) {a b η : ℝ} (hwidth : b - a ≤ η) :
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b))))
        positiveParameterFilter ≤
      sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) + η := by
  let g : PositiveParameter → EReal :=
    scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id (C ∩ φ ⁻¹' Set.Icc a b)
  have hPointwise :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b))) ≤
          (b : EReal) + g ε := by
    intro ε
    -- Proof comment: on the slice `C ∩ φ ⁻¹' Set.Icc a b`, the potential is bounded above by
    -- the right endpoint `b`.
    simpa [g] using
      (restrictedLaplaceExponent_le_upperControlOnSet
        (μ := μ) (φ := φ) (A := C ∩ φ ⁻¹' Set.Icc a b) (c := b)
        (fun x hx ↦ by
          have hxIcc : a ≤ φ x ∧ φ x ≤ b := by
            simpa [Set.mem_preimage, Set.mem_Icc] using hx.2
          exact hxIcc.2) ε)
  have hPointwiseLimsup :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) *
              ENNReal.log
                (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                  ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b))))
          positiveParameterFilter ≤
        Filter.limsup (fun ε : PositiveParameter ↦ (b : EReal) + g ε) positiveParameterFilter := by
    exact Filter.limsup_le_limsup (Eventually.of_forall hPointwise)
  have hAddLimsup :
      Filter.limsup (fun ε : PositiveParameter ↦ (b : EReal) + g ε) positiveParameterFilter ≤
        (b : EReal) + Filter.limsup g positiveParameterFilter := by
    -- Proof comment: separate the fixed right-endpoint contribution from the logarithmic mass.
    simpa only [Filter.limsup_const, Pi.add_def] using
      (EReal.limsup_add_le
        (u := fun _ : PositiveParameter ↦ (b : EReal))
        (v := g) (f := positiveParameterFilter)
        (Or.inl (by simp)) (Or.inl (by simp)))
  have hSliceClosed : IsClosed (C ∩ φ ⁻¹' Set.Icc a b) := by
    -- Proof comment: the closed LDP bound applies directly to the closed slice.
    exact hC.inter (IsClosed.preimage hφ isClosed_Icc)
  have hClosed :
      Filter.limsup g positiveParameterFilter ≤
        -sInf ((fun x ↦ (I x : EReal)) '' (C ∩ φ ⁻¹' Set.Icc a b)) := by
    simpa [g] using hLDP.closed_upper_bound (C := C ∩ φ ⁻¹' Set.Icc a b) hSliceClosed
  calc
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b))))
        positiveParameterFilter
      ≤ Filter.limsup (fun ε : PositiveParameter ↦ (b : EReal) + g ε) positiveParameterFilter :=
        hPointwiseLimsup
    _ ≤ (b : EReal) + Filter.limsup g positiveParameterFilter := hAddLimsup
    _ ≤ (b : EReal) + (-sInf ((fun x ↦ (I x : EReal)) '' (C ∩ φ ⁻¹' Set.Icc a b))) := by
      gcongr
    _ = (b : EReal) - sInf ((fun x ↦ (I x : EReal)) '' (C ∩ φ ⁻¹' Set.Icc a b)) := by
      rw [sub_eq_add_neg]
    _ ≤ sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) + η :=
      rightEndpoint_sub_sInf_interPreimageIcc_le_sourceSupOnClosed_add
        (I := I) (φ := φ) (C := C) a b η hwidth

/-- A bounded interval `C ∩ φ ⁻¹' Set.Icc a b` is controlled by a
finite cover of width-`η` slices, so its limsup is still at most the source supremum on `C` plus
`η`. -/
private theorem restrictedCompactIntervalLimsup_le_sourceSupOnClosed_add
    [TopologicalSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hLDP : HasLargeDeviationsPrinciple μ I) (hφ : Continuous φ)
    {C : Set E} (hC : IsClosed C) {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b))))
        positiveParameterFilter ≤
      sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) + η := by
  classical
  obtain ⟨s, hcover, hwidth⟩ := existsIccCoverWithWidth a b η hab hη
  let pieceSet : ℝ → Set E := fun c ↦ C ∩ φ ⁻¹' Set.Icc (c - η / 2) (c + η / 2)
  let piece : ℝ → PositiveParameter → ℝ≥0∞ := fun c ε ↦
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict (pieceSet c))
  have hCoverOnC :
      C ∩ φ ⁻¹' Set.Icc a b ⊆ ⋃ c ∈ (s : Set ℝ), pieceSet c := by
    intro x hx
    have hxIcc : φ x ∈ Set.Icc a b := by
      simpa [Set.mem_preimage] using hx.2
    rcases Set.mem_iUnion.1 (hcover hxIcc) with ⟨c, hc⟩
    rcases Set.mem_iUnion.1 hc with ⟨hcS, hcx⟩
    exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hcS, ⟨hx.1, hcx⟩⟩⟩
  have hIntegralBound :
      ∀ ε : PositiveParameter,
        ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b)) ≤
          s.sum fun c ↦ piece c ε := by
    intro ε
    have hMeasure :
        (μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b) ≤
          s.sum fun c ↦ (μ ε : Measure E).restrict (pieceSet c) := by
      -- Proof comment: the restriction to the bounded middle strip is dominated by the sum of the
      -- finitely many slice restrictions from the interval cover.
      exact restrict_le_sum_restrict_of_subset_iUnion
        (ν := (μ ε : Measure E)) (A := C ∩ φ ⁻¹' Set.Icc a b) (s := s) (B := pieceSet) hCoverOnC
    have hIntegral :
        ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b)) ≤
          ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            (s.sum fun c ↦ (μ ε : Measure E).restrict (pieceSet c)) := by
      exact lintegral_mono' hMeasure le_rfl
    calc
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
          ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b))
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            (s.sum fun c ↦ (μ ε : Measure E).restrict (pieceSet c)) := hIntegral
      _ = s.sum fun c ↦ piece c ε := by
        simpa [piece] using
          (MeasureTheory.lintegral_finsetSum_measure
            (s := s)
            (f := fun x : E ↦ ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))))
            (μ := fun c ↦ (μ ε : Measure E).restrict (pieceSet c)))
  have hPointwiseLog :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b))) ≤
          ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun c ↦ piece c ε) := by
    intro ε
    have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
      exact_mod_cast le_of_lt ε.2
    exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log (hIntegralBound ε)) hε
  have hPiece :
      ∀ c ∈ s,
        Filter.limsup
            (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (piece c ε))
            positiveParameterFilter ≤
          sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) + η := by
    intro c hc
    -- Proof comment: each cover piece has width at most `η`, so the single-slice estimate applies.
    simpa [piece, pieceSet] using
      (restrictedIccSliceLimsup_le_sourceSupOnClosed_add
        (μ := μ) (I := I) (φ := φ) hLDP hφ hC
        (a := c - η / 2) (b := c + η / 2) (η := η) (hwidth c hc))
  have hSumBound :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun c ↦ piece c ε))
          positiveParameterFilter ≤
        sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) + η := by
    calc
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun c ↦ piece c ε))
          positiveParameterFilter
        ≤ ⨆ c ∈ s,
            Filter.limsup
              (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (piece c ε))
              positiveParameterFilter :=
          scaledLogFinsetSumLimsup_le_iSup (s := s) (u := piece)
      _ ≤ sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) + η := by
        refine iSup_le ?_
        intro c
        refine iSup_le ?_
        intro hc
        exact hPiece c hc
  calc
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ φ ⁻¹' Set.Icc a b))))
        positiveParameterFilter
      ≤ Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (s.sum fun c ↦ piece c ε))
          positiveParameterFilter := by
            exact Filter.limsup_le_limsup (Eventually.of_forall hPointwiseLog)
    _ ≤ sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) + η := hSumBound

/-- The left strip `C ∩ {φ ≤ -R}` contributes at most `-R`, because the
remaining logarithmic mass is nonpositive under a probability measure. -/
private theorem restrictedLeftTailLimsup_le
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ) (C : Set E) (R : ℝ) :
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ {x | φ x ≤ -R}))))
        positiveParameterFilter ≤
      (-R : EReal) := by
  let A : Set E := C ∩ {x | φ x ≤ -R}
  let g : PositiveParameter → EReal :=
    scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id A
  have hPointwise :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict A)) ≤
          (-R : EReal) + g ε := by
    intro ε
    -- Proof comment: the potential is pointwise bounded above by `-R` on the left strip.
    simpa [A, g] using
      (restrictedLaplaceExponent_le_upperControlOnSet
        (μ := μ) (φ := φ) (A := A) (c := -R) (fun x hx ↦ hx.2) ε)
  have hPointwise_le :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ {x | φ x ≤ -R}))) ≤
          (-R : EReal) := by
    intro ε
    calc
      ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
              ((μ ε : Measure E).restrict (C ∩ {x | φ x ≤ -R})))
        ≤ (-R : EReal) + g ε := by
            simpa [A] using hPointwise ε
      _ ≤ (-R : EReal) + 0 := by
        gcongr
        exact scaledLogMassAlong_nonpos_of_probability (μ := μ) (s := A) ε
      _ = (-R : EReal) := by simp
  -- Proof comment: the pointwise left-strip bound passes directly to the limsup.
  calc
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                ((μ ε : Measure E).restrict (C ∩ {x | φ x ≤ -R}))))
        positiveParameterFilter
      ≤ Filter.limsup (fun _ : PositiveParameter ↦ (-R : EReal)) positiveParameterFilter := by
          exact Filter.limsup_le_limsup (Eventually.of_forall hPointwise_le)
    _ = (-R : EReal) := by simp

/-- For a probability family satisfying an LDP with rate `I`, a continuous
potential with negligible upper exponential tails has restricted Laplace limsup on each closed
set `C` at most `sup_{x ∈ C} (φ x - I x)`. -/
theorem limsup_restrictedLaplace_le_sSup_sub_rate
    [TopologicalSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hLDP : HasLargeDeviationsPrinciple μ I) (hφ : Continuous φ)
    {C : Set E} (hC : IsClosed C)
    (h_tail :
      sInf (Set.range fun M : {M : ℝ // 0 < M} ↦
        Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict
                {x | M.1 ≤ φ x})))
          positiveParameterFilter) = ⊥) :
    Filter.limsup
        (fun ε : PositiveParameter ↦
          ((ε : ℝ) : EReal) *
            ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict C)))
        positiveParameterFilter ≤
      sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) := by
  let S : EReal := sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C))
  let laplaceExponent : PositiveParameter → EReal := fun ε ↦
    ((ε : ℝ) : EReal) *
      ENNReal.log
        (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict C))
  refine (EReal.le_of_forall_lt_iff_le
    (x := S) (y := Filter.limsup laplaceExponent positiveParameterFilter)).1 ?_
  intro y hSy
  obtain ⟨η, hη, hSη_lt⟩ : ∃ η : ℝ, 0 < η ∧ S + η < y := by
    by_cases hSbot : S = ⊥
    · refine ⟨1, zero_lt_one, ?_⟩
      simpa [hSbot] using (EReal.bot_lt_coe y)
    · have hStop : S ≠ ⊤ := by
        intro hStop
        simpa [hStop] using hSy
      let η : ℝ := (y - S.toReal) / 2
      have hStoReal_lt : S.toReal < y := by
        have hSy' : ((S.toReal : ℝ) : EReal) < y := by
          simpa [EReal.coe_toReal hStop hSbot] using hSy
        exact EReal.coe_lt_coe_iff.1 hSy'
      have hη : 0 < η := by
        dsimp [η]
        linarith
      have hSη_lt : S + η < y := by
        rw [← EReal.coe_toReal hStop hSbot, ← EReal.coe_add]
        dsimp [η]
        exact_mod_cast (by linarith : S.toReal + (y - S.toReal) / 2 < y)
      exact ⟨η, hη, hSη_lt⟩
  obtain ⟨M, hTailM⟩ :
      ∃ M : {M : ℝ // 0 < M},
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) *
                ENNReal.log
                  (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                    ((μ ε : Measure E).restrict {x | M.1 ≤ φ x})))
            positiveParameterFilter < y := by
    by_contra hM
    push Not at hM
    have hyInf :
        (y : EReal) ≤
          sInf
            (Set.range fun M : {M : ℝ // 0 < M} ↦
              Filter.limsup
                (fun ε : PositiveParameter ↦
                  ((ε : ℝ) : EReal) *
                    ENNReal.log
                      (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                        ((μ ε : Measure E).restrict {x | M.1 ≤ φ x})))
                positiveParameterFilter) := by
      refine le_sInf ?_
      rintro z ⟨M, rfl⟩
      exact hM M
    simpa [h_tail] using hyInf
  let R : ℝ := max 1 (-y + 1)
  have hRpos : 0 < R := by
    exact lt_of_lt_of_le zero_lt_one (by
      dsimp [R]
      exact le_max_left 1 (-y + 1))
  have hLeftLevel : (-R : EReal) < y := by
    have hRLower : -y + 1 ≤ R := by
      dsimp [R]
      exact le_max_right 1 (-y + 1)
    have hLeftLevelReal : -R < y := by
      linarith
    exact_mod_cast hLeftLevelReal
  have hMidOrder : -R ≤ M.1 := by
    linarith [hRpos, M.2]
  let partSet : Fin 3 → Set E
    | 0 => C ∩ {x | φ x ≤ -R}
    | 1 => C ∩ φ ⁻¹' Set.Icc (-R) M.1
    | _ => C ∩ {x | M.1 ≤ φ x}
  let part : Fin 3 → PositiveParameter → ℝ≥0∞ := fun i ε ↦
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict (partSet i))
  have hCoverOnC : C ⊆ ⋃ i ∈ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)), partSet i := by
    intro x hxC
    by_cases hLeft : φ x ≤ -R
    · exact Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨by simp, ⟨hxC, hLeft⟩⟩⟩
    · by_cases hMid : φ x ≤ M.1
      · have hxIcc : φ x ∈ Set.Icc (-R) M.1 := ⟨(lt_of_not_ge hLeft).le, hMid⟩
        exact Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2 ⟨by simp, ⟨hxC, hxIcc⟩⟩⟩
      · exact Set.mem_iUnion.2 ⟨2, Set.mem_iUnion.2 ⟨by simp, ⟨hxC, le_of_not_ge hMid⟩⟩⟩
  have hIntegralBound :
      ∀ ε : PositiveParameter,
        ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict C) ≤
          Finset.univ.sum fun i : Fin 3 ↦ part i ε := by
    intro ε
    have hMeasure :
        (μ ε : Measure E).restrict C ≤
          Finset.univ.sum fun i : Fin 3 ↦ (μ ε : Measure E).restrict (partSet i) := by
      -- Proof comment: split the closed set into the left strip, the bounded middle strip, and
      -- the upper tail.
      exact restrict_le_sum_restrict_of_subset_iUnion
        (ν := (μ ε : Measure E)) (A := C) (s := Finset.univ) (B := partSet) hCoverOnC
    have hIntegral :
        ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict C) ≤
          ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            (Finset.univ.sum fun i : Fin 3 ↦ (μ ε : Measure E).restrict (partSet i)) := by
      exact lintegral_mono' hMeasure le_rfl
    calc
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict C)
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            (Finset.univ.sum fun i : Fin 3 ↦ (μ ε : Measure E).restrict (partSet i)) := hIntegral
      _ = Finset.univ.sum fun i : Fin 3 ↦ part i ε := by
        simpa [part] using
          (MeasureTheory.lintegral_finsetSum_measure
            (s := Finset.univ)
            (f := fun x : E ↦ ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))))
            (μ := fun i : Fin 3 ↦ (μ ε : Measure E).restrict (partSet i)))
  have hPointwiseLog :
      ∀ ε : PositiveParameter,
        laplaceExponent ε ≤
          ((ε : ℝ) : EReal) *
            ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε) := by
    intro ε
    have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
      exact_mod_cast le_of_lt ε.2
    simpa [laplaceExponent] using
      (mul_le_mul_of_nonneg_left (ENNReal.log_le_log (hIntegralBound ε)) hε)
  have hPart0 :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (part 0 ε))
          positiveParameterFilter ≤
        (-R : EReal) := by
    -- Proof comment: the left strip is controlled by the deterministic bound `φ ≤ -R`.
    simpa [part, partSet] using
      (restrictedLeftTailLimsup_le (μ := μ) (φ := φ) (C := C) R)
  have hPart1 :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (part 1 ε))
          positiveParameterFilter ≤
        S + η := by
    -- Proof comment: the bounded middle strip is exactly the compact-interval estimate.
    simpa [S, part, partSet] using
      (restrictedCompactIntervalLimsup_le_sourceSupOnClosed_add
        (μ := μ) (I := I) (φ := φ) hLDP hφ hC
        (a := -R) (b := M.1) (η := η) hMidOrder hη)
  have hPart2 :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (part 2 ε))
          positiveParameterFilter < y := by
    have hPointwisePart2 :
        ∀ ε : PositiveParameter,
          ((ε : ℝ) : EReal) * ENNReal.log (part 2 ε) ≤
            ((ε : ℝ) : EReal) *
              ENNReal.log
                (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                  ((μ ε : Measure E).restrict {x | M.1 ≤ φ x})) := by
      intro ε
      have hIntegral :
          part 2 ε ≤
            ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
              ((μ ε : Measure E).restrict {x | M.1 ≤ φ x}) := by
        -- Proof comment: the restricted tail over `C` is dominated by the global tail from the
        -- hypothesis.
        exact lintegral_mono'
          (Measure.restrict_mono (by intro x hx; exact hx.2) le_rfl) le_rfl
      have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
        exact_mod_cast le_of_lt ε.2
      exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log hIntegral) hε
    have hTailLe :
        Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (part 2 ε))
            positiveParameterFilter ≤
          Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) *
                ENNReal.log
                  (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
                    ((μ ε : Measure E).restrict {x | M.1 ≤ φ x})))
            positiveParameterFilter := by
      exact Filter.limsup_le_limsup (Eventually.of_forall hPointwisePart2)
    exact lt_of_le_of_lt hTailLe hTailM
  have hSumBound :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) *
              ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
          positiveParameterFilter ≤
        y := by
    calc
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) *
              ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
          positiveParameterFilter
        ≤
          ⨆ i ∈ (Finset.univ : Finset (Fin 3)),
            Filter.limsup
              (fun ε : PositiveParameter ↦
                ((ε : ℝ) : EReal) * ENNReal.log (part i ε))
              positiveParameterFilter :=
        scaledLogFinsetSumLimsup_le_iSup (s := Finset.univ) (u := part)
      _ ≤ y := by
        refine iSup_le ?_
        intro i
        refine iSup_le ?_
        intro hi
        fin_cases i
        · exact hPart0.trans hLeftLevel.le
        · exact hPart1.trans hSη_lt.le
        · exact hPart2.le
  calc
    Filter.limsup laplaceExponent positiveParameterFilter
      ≤
        Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) *
              ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
          positiveParameterFilter := by
            exact Filter.limsup_le_limsup (Eventually.of_forall hPointwiseLog)
    _ ≤ y := hSumBound

/-- Under the upper exponential tail condition, the limsup of the scaled logarithm of
the unrestricted Laplace functional is strictly below `⊤`. -/
theorem limsup_varadhanLaplaceFunctional_lt_top
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ)
    (h_tail :
      sInf (Set.range fun M : {M : ℝ // 0 < M} ↦
        Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (varadhanTailLaplaceFunctional μ φ M.1 ε))
          positiveParameterFilter) = ⊥) :
    Filter.limsup
      (fun ε : PositiveParameter ↦
        ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε))
      positiveParameterFilter < ⊤ := by
  let numerator : Set E → PositiveParameter → EReal := fun s ε ↦
    ((ε : ℝ) : EReal) *
      ENNReal.log
        (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict s))
  let C : Set E := Set.univ
  obtain ⟨M, hTailM⟩ :
      ∃ M : {M : ℝ // 0 < M},
        Filter.limsup (numerator {x | M.1 ≤ φ x}) positiveParameterFilter < (0 : EReal) := by
    -- Proof comment: choose one positive tail level whose restricted numerator limsup is already
    -- strictly negative; this supplies a finite global upper cutoff for the numerator.
    by_contra hM
    push Not at hM
    have hZeroInf :
        (0 : EReal) ≤
          sInf
            (Set.range fun M : {M : ℝ // 0 < M} ↦
              Filter.limsup (numerator {x | M.1 ≤ φ x}) positiveParameterFilter) := by
      refine le_sInf ?_
      rintro z ⟨M, rfl⟩
      exact hM M
    have hTail := h_tail
    rw [show (sInf (Set.range fun M : {M : ℝ // 0 < M} ↦
      Filter.limsup (numerator {x | M.1 ≤ φ x}) positiveParameterFilter)) = ⊥ from hTail]
      at hZeroInf
    exact (not_le_of_gt (EReal.bot_lt_coe 0)) hZeroInf
  let partSet : Fin 3 → Set E
    | 0 => C ∩ {x | φ x ≤ 0}
    | 1 => C ∩ φ ⁻¹' Set.Icc 0 M.1
    | _ => C ∩ {x | M.1 ≤ φ x}
  let part : Fin 3 → PositiveParameter → ℝ≥0∞ := fun i ε ↦
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict (partSet i))
  have hCoverOnC :
      C ⊆ ⋃ i ∈ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)), partSet i := by
    -- Proof comment: split `C` into the left strip `φ ≤ 0`, the bounded middle strip
    -- `0 ≤ φ ≤ M`, and the upper tail `M ≤ φ`.
    intro x hxC
    by_cases hLeft : φ x ≤ 0
    · exact Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨by simp, ⟨hxC, hLeft⟩⟩⟩
    · by_cases hMid : φ x ≤ M.1
      · have hxIcc : φ x ∈ Set.Icc (0 : ℝ) M.1 := ⟨(lt_of_not_ge hLeft).le, hMid⟩
        exact Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2 ⟨by simp, ⟨hxC, hxIcc⟩⟩⟩
      · exact Set.mem_iUnion.2 ⟨2, Set.mem_iUnion.2 ⟨by simp, ⟨hxC, le_of_not_ge hMid⟩⟩⟩
  have hIntegralBound :
      ∀ ε : PositiveParameter,
        ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict C) ≤
          Finset.univ.sum fun i : Fin 3 ↦ part i ε := by
    intro ε
    have hMeasure :
        (μ ε : Measure E).restrict C ≤
          Finset.univ.sum fun i : Fin 3 ↦ (μ ε : Measure E).restrict (partSet i) := by
      -- Proof comment: the restriction to `C` is dominated by the sum of the three strip
      -- restrictions.
      exact restrict_le_sum_restrict_of_subset_iUnion
        (ν := (μ ε : Measure E)) (A := C) (s := Finset.univ) (B := partSet) hCoverOnC
    have hIntegral :
        ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict C) ≤
          ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            (Finset.univ.sum fun i : Fin 3 ↦ (μ ε : Measure E).restrict (partSet i)) := by
      exact lintegral_mono' hMeasure le_rfl
    calc
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict C)
        ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
            (Finset.univ.sum fun i : Fin 3 ↦ (μ ε : Measure E).restrict (partSet i)) := hIntegral
      _ = Finset.univ.sum fun i : Fin 3 ↦ part i ε := by
        simpa [part] using
          (MeasureTheory.lintegral_finsetSum_measure
            (s := Finset.univ)
            (f := fun x : E ↦ ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))))
            (μ := fun i : Fin 3 ↦ (μ ε : Measure E).restrict (partSet i)))
  have hPointwiseLog :
      ∀ ε : PositiveParameter,
        numerator C ε ≤
          ((ε : ℝ) : EReal) * ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε) := by
    intro ε
    have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
      exact_mod_cast le_of_lt ε.2
    simpa [numerator] using
      (mul_le_mul_of_nonneg_left (ENNReal.log_le_log (hIntegralBound ε)) hε)
  have hPart0 :
      Filter.limsup
          (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (part 0 ε))
          positiveParameterFilter ≤
        (0 : EReal) := by
    -- Proof comment: the left strip has the deterministic upper control `φ ≤ 0`.
    simpa [part, partSet] using
      (restrictedLeftTailLimsup_le (μ := μ) (φ := φ) (C := C) (R := 0))
  have hPart1Pointwise :
      ∀ ε : PositiveParameter,
        ((ε : ℝ) : EReal) * ENNReal.log (part 1 ε) ≤ (M.1 : EReal) := by
    intro ε
    calc
      ((ε : ℝ) : EReal) * ENNReal.log (part 1 ε)
        ≤ (M.1 : EReal) +
            scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id (partSet 1) ε := by
              simpa [part, partSet] using
                (restrictedLaplaceExponent_le_upperControlOnSet
                  (μ := μ) (φ := φ) (A := partSet 1) (c := M.1)
                  (fun x hx ↦ by
                    have hxIcc : (0 : ℝ) ≤ φ x ∧ φ x ≤ M.1 := by
                      simpa [Set.mem_preimage, Set.mem_Icc] using hx.2
                    exact hxIcc.2) ε)
      _ ≤ (M.1 : EReal) + 0 := by
        gcongr
        exact scaledLogMassAlong_nonpos_of_probability (μ := μ) (s := partSet 1) ε
      _ = (M.1 : EReal) := by simp
  have hPart1 :
      Filter.limsup
          (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (part 1 ε))
          positiveParameterFilter ≤
        (M.1 : EReal) := by
    exact
      (Filter.limsup_le_limsup (Eventually.of_forall hPart1Pointwise)).trans <| by
        simp
  have hPart2 :
      Filter.limsup
          (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (part 2 ε))
          positiveParameterFilter < (0 : EReal) := by
    have hPointwisePart2 :
        ∀ ε : PositiveParameter,
          ((ε : ℝ) : EReal) * ENNReal.log (part 2 ε) ≤ numerator {x | M.1 ≤ φ x} ε := by
      intro ε
      have hIntegral :
          part 2 ε ≤
            ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂
              ((μ ε : Measure E).restrict {x | M.1 ≤ φ x}) := by
        -- Proof comment: the tail inside `C` is bounded by the global tail selected by `M`.
        exact lintegral_mono'
          (Measure.restrict_mono (by intro x hx; exact hx.2) le_rfl) le_rfl
      have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
        exact_mod_cast le_of_lt ε.2
      simpa [numerator, part] using
        (mul_le_mul_of_nonneg_left (ENNReal.log_le_log hIntegral) hε)
    have hTailLe :
        Filter.limsup
            (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (part 2 ε))
            positiveParameterFilter ≤
          Filter.limsup (numerator {x | M.1 ≤ φ x}) positiveParameterFilter := by
      exact Filter.limsup_le_limsup (Eventually.of_forall hPointwisePart2)
    exact lt_of_le_of_lt hTailLe hTailM
  have hM_nonneg : (0 : EReal) ≤ (M.1 : EReal) := by
    exact_mod_cast M.2.le
  have hSumBound :
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
          positiveParameterFilter ≤
        (M.1 : EReal) := by
    calc
      Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
          positiveParameterFilter
        ≤
          ⨆ i ∈ (Finset.univ : Finset (Fin 3)),
            Filter.limsup
              (fun ε : PositiveParameter ↦ ((ε : ℝ) : EReal) * ENNReal.log (part i ε))
              positiveParameterFilter :=
        scaledLogFinsetSumLimsup_le_iSup (s := Finset.univ) (u := part)
      _ ≤ (M.1 : EReal) := by
        refine iSup_le ?_
        intro i
        refine iSup_le ?_
        intro hi
        fin_cases i
        · exact hPart0.trans hM_nonneg
        · exact hPart1
        · exact hPart2.le.trans hM_nonneg
  have hNumeratorBound :
      Filter.limsup (numerator C) positiveParameterFilter ≤ (M.1 : EReal) := by
    calc
      Filter.limsup (numerator C) positiveParameterFilter
        ≤ Filter.limsup
            (fun ε : PositiveParameter ↦
              ((ε : ℝ) : EReal) * ENNReal.log (Finset.univ.sum fun i : Fin 3 ↦ part i ε))
            positiveParameterFilter := by
              exact Filter.limsup_le_limsup (Eventually.of_forall hPointwiseLog)
      _ ≤ (M.1 : EReal) := hSumBound
  have hFinite := hNumeratorBound.trans_lt (EReal.coe_lt_top M.1)
  simpa [C, numerator, varadhanLaplaceFunctional_def] using hFinite

end ProbabilityTheory
