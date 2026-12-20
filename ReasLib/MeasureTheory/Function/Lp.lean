/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.MeasureTheory.Measure.Exhaustion
import ReasLib.MeasureTheory.MeasurableSpace.CountableCover
import ReasLib.MeasureTheory.Integral.Countable

/-!
# Comparing `Lᵖ` spaces at different exponents

For finite measures, the module bounds lower-exponent norms by higher-exponent
norms using a power of the total mass and constructs the continuous linear
inclusion of the corresponding real `Lᵖ` spaces. If all nonnull measurable
sets have measure bounded below by a fixed positive number, real `Lᵖ` functions
are essentially bounded and also belong to the higher-exponent spaces.
For an infinite σ-finite measure, the module constructs functions in a
higher-exponent space that fail to belong to a lower-exponent space.
-/

public section

open scoped MeasureTheory

namespace MeasureTheory

universe u v

section

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {H : Type v} [NormedAddCommGroup H]

/-- On a finite measure space, if `f` belongs to `L^n`, its norm raised to any natural power
`k ≤ n` is integrable. -/
theorem MemLp.integrable_norm_pow_of_le {f : Ω → H} {n k : ℕ}
    (hf : MemLp f n μ) (hkn : k ≤ n) : Integrable (fun ω ↦ ‖f ω‖ ^ k) μ := by
  have hk : MemLp f k μ := hf.mono_exponent (by exact_mod_cast hkn)
  exact hk.integrable_norm_pow'

-- Proof sketch: rewrite the two norm expressions as the corresponding
-- `MeasureTheory.eLpNorm` expressions for exponents `ENNReal.ofReal p` and `ENNReal.ofReal q`,
-- then apply `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ` to `x`. The hypothesis
-- `hpq : p < q` supplies the required exponent monotonicity.
/-- For a finite measure `μ` and real exponents `0 < p < q`, the integral expression
for the Lᵖ norm of an Lᑫ function is bounded by its Lᑫ norm times the real total mass
of `μ` raised to `1 / p - 1 / q`. -/
theorem integral_norm_rpow_root_le_mul_of_lt
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) {x : Ω → H}
    (hx : MemLp x (ENNReal.ofReal q) μ) :
    (∫ ω, ‖x ω‖ ^ p ∂μ) ^ (1 / p) ≤
      ((μ Set.univ).toReal) ^ (1 / p - 1 / q) * (∫ ω, ‖x ω‖ ^ q ∂μ) ^ (1 / q) := by
  let p' : ENNReal := ENNReal.ofReal p
  let q' : ENNReal := ENNReal.ofReal q
  have hq : 0 < q := lt_trans hp hpq
  have hp'_ne_zero : p' ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hq'_ne_zero : q' ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hpq' : p' ≤ q' := ENNReal.ofReal_le_ofReal hpq.le
  have hx' : MemLp x p' μ := hx.mono_exponent hpq'
  have h_exp_nonneg : 0 ≤ 1 / p'.toReal - 1 / q'.toReal := by
    have h_inv : q⁻¹ ≤ p⁻¹ := by
      exact (inv_le_inv₀ hq hp).2 hpq.le
    simpa [p', q', hp.le, hq.le, sub_nonneg, one_div] using h_inv
  have h_compare :
      eLpNorm x p' μ ≤ eLpNorm x q' μ * μ Set.univ ^ (1 / p'.toReal - 1 / q'.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq' hx.aestronglyMeasurable
  have h_rhs_ne_top :
      eLpNorm x q' μ * μ Set.univ ^ (1 / p'.toReal - 1 / q'.toReal) ≠ ⊤ := by
    refine ENNReal.mul_ne_top hx.eLpNorm_ne_top ?_
    exact (ENNReal.rpow_lt_top_of_nonneg h_exp_nonneg (measure_lt_top μ Set.univ).ne).ne
  have h_real :
      (eLpNorm x p' μ).toReal ≤
        (eLpNorm x q' μ * μ Set.univ ^ (1 / p'.toReal - 1 / q'.toReal)).toReal :=
    (ENNReal.toReal_le_toReal hx'.eLpNorm_ne_top h_rhs_ne_top).2 h_compare
  rw [ENNReal.toReal_mul, toReal_eLpNorm,
    toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp'_ne_zero ENNReal.ofReal_ne_top hx'.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hq'_ne_zero ENNReal.ofReal_ne_top hx.aestronglyMeasurable,
    ← ENNReal.toReal_rpow] at h_real
  simpa [p', q', hp.le, hq.le, one_div, mul_comm] using h_real

/-- On a probability space, for real exponents `0 < p < q`, the Lᵖ norm of a
real-valued Lᑫ function is at most its Lᑫ norm, with both norms expressed as
roots of integrals of powers of absolute values. -/
theorem integral_abs_rpow_root_le_of_lt
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal q) P) :
    (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ (∫ ω, |X ω| ^ q ∂P) ^ (1 / q) := by
  simpa [Real.norm_eq_abs, measure_univ] using
    MeasureTheory.integral_norm_rpow_root_le_mul_of_lt hp hpq hX

end

section

open scoped ENNReal

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A measurable set with measure strictly below the uniform lower
bound must be null. -/
private lemma measure_eq_zero_of_lt_lower_bound
    {a : NNReal}
    (ha_lower :
      ∀ ⦃A : Set Ω⦄, MeasurableSet A → μ A ≠ 0 → (a : ENNReal) ≤ μ A)
    {S : Set Ω} (hS_meas : MeasurableSet S) (hS_lt : μ S < (a : ENNReal)) :
    μ S = 0 := by
  -- A nonnull set would contradict the lower bound immediately.
  by_contra hS_nonzero
  exact (not_lt_of_ge (ha_lower hS_meas hS_nonzero)) hS_lt

/-- If the weak norm superlevel set at a finite threshold `ε` is null, the real norm is
almost everywhere at most `ε.toReal`. -/
private lemma ae_norm_le_of_measure_superlevel_eq_zero
    {f : Ω →ₘ[μ] ℝ} {ε : ENNReal} (hε_ne_top : ε ≠ ∞)
    (hS_zero : μ {x | ε ≤ (‖f x‖₊ : ENNReal)} = 0) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ ε.toReal := by
  -- First move the null-set statement into an a.e. complement statement.
  have hS_ae : ∀ᵐ x ∂μ, x ∉ {x | ε ≤ (‖f x‖₊ : ENNReal)} :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hS_zero
  filter_upwards [hS_ae] with x hx
  -- Then convert the strict `ENNReal` inequality back to a real-valued norm bound.
  have hx_lt : (‖f x‖₊ : ENNReal) < ε := lt_of_not_ge hx
  have hx_real_lt : ((‖f x‖₊ : ENNReal).toReal) < ε.toReal :=
    (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hε_ne_top).2 hx_lt
  simpa using hx_real_lt.le

/-- If nonnull measurable sets have a uniform positive lower bound on their measures,
every real-valued `L^p` class with `1 ≤ p` has a nonnegative almost-everywhere norm bound. -/
theorem Lp.exists_ae_norm_le_of_measure_lower_bound
    (hμ :
      ∃ a : NNReal,
        0 < a ∧ ∀ ⦃A : Set Ω⦄, MeasurableSet A → μ A ≠ 0 → (a : ENNReal) ≤ μ A)
    {p : ENNReal} (hp : 1 ≤ p) {f : Ω →ₘ[μ] ℝ} (hf : f ∈ Lp ℝ p μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  by_cases hp_top : p = ∞
  · -- In the `L^∞` case, the standard essential-supremum bound gives the required constant.
    have hf_top : MemLp f ∞ μ := by
      simpa [hp_top] using (Lp.mem_Lp_iff_memLp (f := f)).1 hf
    refine ⟨lpNorm f ∞ μ, lpNorm_nonneg, ?_⟩
    simpa using ae_le_lpNorm_exponent_top hf_top
  rcases hμ with ⟨a, ha_pos, ha_lower⟩
  have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  let F : Lp ℝ p μ := ⟨f, hf⟩
  let K : ENNReal := ENNReal.ofReal ‖F‖ ^ p.toReal
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K.toReal / (a : ℝ) < n + 1 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, K.toReal / (a : ℝ) < m := exists_nat_gt (K.toReal / (a : ℝ))
    have hm_succ : (m : ℝ) < m + 1 := by
      exact_mod_cast Nat.lt_succ_self m
    exact ⟨m, lt_trans hm hm_succ⟩
  have hK_lt : K.toReal < (a : ℝ) * (n + 1) := by
    have ha_real_pos : 0 < (a : ℝ) := ha_pos
    have : K.toReal < (n + 1 : ℝ) * a := by
      exact (div_lt_iff₀ ha_real_pos).1 <| by simpa using hn
    simpa [mul_comm] using this
  let ε : ENNReal := (n + 1 : ENNReal) ^ (1 / p.toReal)
  let S : Set Ω := {x | ε ≤ (‖f x‖₊ : ENNReal)}
  have hS_meas : MeasurableSet S := by
    -- The superlevel set is measurable because the representative is strongly measurable.
    exact measurableSet_le measurable_const
      (measurable_coe_nnreal_ennreal.comp f.stronglyMeasurable.nnnorm.measurable)
  have hε_pow : ε ^ p.toReal = n + 1 := by
    -- The threshold was chosen so that its `p`th power is exactly `n + 1`.
    dsimp [ε]
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp_toReal_pos.ne', ENNReal.rpow_one]
  have hmarkovPow : ε ^ p.toReal * μ S ≤ K := by
    -- This is the direct Markov estimate on the native superlevel set.
    simpa [F, K, S, enorm_eq_nnnorm] using Lp.mul_meas_ge_le_pow_enorm' F hp_ne_zero hp_top ε
  have hmarkov : (n + 1 : ENNReal) * μ S ≤ K := by
    -- Rewrite the powered threshold to the integer level chosen above.
    calc
      (n + 1 : ENNReal) * μ S = ε ^ p.toReal * μ S := by rw [hε_pow]
      _ ≤ K := hmarkovPow
  have hK_ne_top : K ≠ ∞ := by
    exact (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top).ne
  have hS_lt : μ S < (a : ENNReal) := by
    -- Otherwise `μ S ≥ a`, and the Markov inequality contradicts the choice of `n`.
    by_contra hS_not_lt
    have ha_le : (a : ENNReal) ≤ μ S := le_of_not_gt hS_not_lt
    have hna_le_K : (n + 1 : ENNReal) * (a : ENNReal) ≤ K := by
      exact le_trans (mul_le_mul_right ha_le (n + 1 : ENNReal)) hmarkov
    have hna_le_real : (n + 1 : ℝ) * a ≤ K.toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top] using
        ENNReal.toReal_mono hK_ne_top hna_le_K
    have hna_le_real' : (a : ℝ) * (n + 1) ≤ K.toReal := by
      simpa [mul_comm] using hna_le_real
    exact (not_lt_of_ge hna_le_real') hK_lt
  have hS_zero : μ S = 0 := measure_eq_zero_of_lt_lower_bound ha_lower hS_meas hS_lt
  have hε_ne_top : ε ≠ ∞ := by
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)).ne
  refine ⟨ε.toReal, ENNReal.toReal_nonneg, ?_⟩
  -- The nullity of the superlevel set gives the required a.e. real-valued bound.
  exact ae_norm_le_of_measure_superlevel_eq_zero hε_ne_top hS_zero

/-- An almost-everywhere bound upgrades `MemLp f p' μ` to
`MemLp f p μ` when `1 ≤ p' ≤ p < ∞`. -/
theorem memLp_of_memLp_of_ae_norm_le
    {f : Ω → ℝ} {p' p : ENNReal}
    (hp' : 1 ≤ p') (hp'le : p' ≤ p) (hp_top : p ≠ ∞)
    (hf : MemLp f p' μ) {C : ℝ} (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    MemLp f p μ := by
  have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_trans hp' hp'le))
  have hp'_ne_zero : p' ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp')
  have hp'_top : p' ≠ ∞ := by
    intro hp'_top
    have hp_le_top : ∞ ≤ p := by
      simpa [hp'_top] using hp'le
    exact hp_top (top_le_iff.mp hp_le_top)
  have htoReal_mono : p'.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp'le
  have hdiff_nonneg : 0 ≤ p.toReal - p'.toReal := sub_nonneg.mpr htoReal_mono
  let B : ℝ := max C 0
  have hfB : ∀ᵐ x ∂μ, ‖f x‖ ≤ B := by
    -- Replace the a.e. bound by a nonnegative one so that `Real.rpow_le_rpow` applies directly.
    filter_upwards [hfC] with x hx
    exact hx.trans (le_max_left _ _)
  have hpow_mem : MemLp (fun x ↦ ‖f x‖ ^ p'.toReal) 1 μ := hf.norm_rpow hp'_ne_zero hp'_top
  have hpow_p : MemLp (fun x ↦ ‖f x‖ ^ p.toReal) 1 μ := by
    -- Compare the `p`-power directly with the `p'`-power using the essential bound `‖f‖ ≤ B`.
    refine hpow_mem.of_le_mul (c := B ^ (p.toReal - p'.toReal))
      ((hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [hfB] with x hx
    have hnorm_nonneg : 0 ≤ ‖f x‖ := norm_nonneg _
    have hpow'_nonneg : 0 ≤ ‖f x‖ ^ p'.toReal := Real.rpow_nonneg hnorm_nonneg _
    have hpow_nonneg : 0 ≤ ‖f x‖ ^ p.toReal := Real.rpow_nonneg hnorm_nonneg _
    have hfactor_le : ‖f x‖ ^ (p.toReal - p'.toReal) ≤ B ^ (p.toReal - p'.toReal) := by
      exact Real.rpow_le_rpow hnorm_nonneg hx hdiff_nonneg
    have hsplit : (p.toReal - p'.toReal) + p'.toReal = p.toReal := sub_add_cancel _ _
    have hsplit_pow :
        ‖f x‖ ^ p.toReal = ‖f x‖ ^ (p.toReal - p'.toReal) * ‖f x‖ ^ p'.toReal := by
      simpa [hsplit] using
        (Real.rpow_add_of_nonneg hnorm_nonneg hdiff_nonneg ENNReal.toReal_nonneg :
          ‖f x‖ ^ ((p.toReal - p'.toReal) + p'.toReal) =
            ‖f x‖ ^ (p.toReal - p'.toReal) * ‖f x‖ ^ p'.toReal)
    have hpow'_norm : ‖‖f x‖ ^ p'.toReal‖ = ‖f x‖ ^ p'.toReal := by
      rw [Real.norm_eq_abs, abs_of_nonneg hpow'_nonneg]
    calc
      ‖‖f x‖ ^ p.toReal‖ = ‖f x‖ ^ p.toReal := by
        rw [Real.norm_eq_abs, abs_of_nonneg hpow_nonneg]
      _ = ‖f x‖ ^ (p.toReal - p'.toReal) * ‖f x‖ ^ p'.toReal := hsplit_pow
      _ ≤ B ^ (p.toReal - p'.toReal) * ‖f x‖ ^ p'.toReal :=
        mul_le_mul_of_nonneg_right hfactor_le hpow'_nonneg
      _ = B ^ (p.toReal - p'.toReal) * ‖‖f x‖ ^ p'.toReal‖ := by
        rw [hpow'_norm]
  have hpow_div : MemLp (fun x ↦ ‖f x‖ ^ p.toReal) (p / p) μ := by
    simpa [ENNReal.div_self hp_ne_zero hp_top] using hpow_p
  exact
    (memLp_norm_rpow_iff (p := p) (q := p) hf.aestronglyMeasurable hp_ne_zero hp_top).mp
      hpow_div

/-- If every measurable set has either zero measure or
measure at least some positive constant, then `L^{p'}(μ)` is a subspace of `L^p(μ)` for
`1 ≤ p' ≤ p ≤ ∞`. -/
theorem Lp.le_of_measure_lower_bound
    (hμ :
      ∃ a : NNReal,
        0 < a ∧ ∀ ⦃A : Set Ω⦄, MeasurableSet A → μ A ≠ 0 → (a : ENNReal) ≤ μ A)
    {p' p : ENNReal} (hp' : 1 ≤ p') (hp'le : p' ≤ p) :
    Lp ℝ p' μ ≤ Lp ℝ p μ := by
  intro f hf
  -- First upgrade the `L^{p'}` control to an essential bound using the measure hypothesis.
  rcases Lp.exists_ae_norm_le_of_measure_lower_bound hμ hp' hf with ⟨C, _, hfC⟩
  by_cases hp_top : p = ∞
  · -- Once we know `f` is essentially bounded, the `p = ∞` case is immediate.
    refine (Lp.mem_Lp_iff_memLp).2 ?_
    simpa [hp_top] using memLp_top_of_bound f.stronglyMeasurable.aestronglyMeasurable C hfC
  -- For finite `p`, compare `‖f‖^p` with a bounded factor times `‖f‖^{p'}`.
  refine (Lp.mem_Lp_iff_memLp).2 ?_
  exact memLp_of_memLp_of_ae_norm_le hp' hp'le hp_top (Lp.mem_Lp_iff_memLp.1 hf) hfC

/-- If every measurable set has measure zero or measure at least a fixed positive constant,
then every real-valued function in `ℒ^{p'}(μ)` also belongs to `ℒ^p(μ)` for `1 ≤ p' ≤ p ≤ ∞`. -/
theorem memLp_of_memLp_of_measure_lower_bound
    (hμ :
      ∃ a : NNReal,
        0 < a ∧ ∀ ⦃A : Set Ω⦄, MeasurableSet A → μ A ≠ 0 → (a : ENNReal) ≤ μ A)
    {f : Ω → ℝ} {p' p : ENNReal}
    (hp' : 1 ≤ p') (hp'le : p' ≤ p) (hf : MemLp f p' μ) :
    MemLp f p μ := by
  let f' : Lp ℝ p' μ := hf.toLp f
  have hf' : ((f' : Ω →ₘ[μ] ℝ) ∈ Lp ℝ p μ) :=
    Lp.le_of_measure_lower_bound hμ hp' hp'le f'.2
  exact MemLp.ae_eq hf.coeFn_toLp <| (Lp.mem_Lp_iff_memLp.1 hf')

end

section

open scoped ENNReal

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

/-- For finite exponents `1 ≤ p' < p < ∞`, there is a real exponent `β` strictly between
`1 / p.toReal` and `1 / p'.toReal`, expressed by the two strict product inequalities. -/
private lemma exists_separating_exponent {p' p : ENNReal}
    (hp' : 1 ≤ p') (hpp : p' < p) (hp_ne_top : p ≠ ⊤) :
    ∃ β : ℝ, 1 < β * p.toReal ∧ β * p'.toReal < 1 := by
  have hp'_ne_top : p' ≠ ⊤ := ne_of_lt (hpp.trans_le le_top)
  have hp'_ne_zero : p' ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp')
  have hp_ne_zero : p ≠ 0 := ne_of_gt ((lt_of_lt_of_le zero_lt_one hp').trans hpp)
  have hp'_toReal_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'_ne_zero hp'_ne_top
  have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_ne_top
  have htoReal : p'.toReal < p.toReal :=
    (ENNReal.toReal_lt_toReal hp'_ne_top hp_ne_top).2 hpp
  have hrecip : 1 / p.toReal < 1 / p'.toReal :=
    one_div_lt_one_div_of_lt hp'_toReal_pos htoReal
  refine ⟨((1 / p.toReal) + (1 / p'.toReal)) / 2, ?_, ?_⟩
  · -- The midpoint lies strictly above `1 / p.toReal`, so multiplying by `p.toReal` gives the
    -- lower threshold `1 < β * p.toReal`.
    field_simp [hp_toReal_pos.ne', hp'_toReal_pos.ne']
    nlinarith
  · -- The same midpoint lies strictly below `1 / p'.toReal`, so multiplying by `p'.toReal` gives
    -- the upper threshold `β * p'.toReal < 1`.
    field_simp [hp_toReal_pos.ne', hp'_toReal_pos.ne']
    nlinarith

-- Proof sketch: decompose the sigma-finite non-finite measure into countably many measurable
-- pieces of positive finite measure, then choose coefficients so that the resulting countably valued
-- function has finite `p`-seminorm but infinite `p'`-seminorm. The canonical `Lp` formulation is
-- a witness in the `AEEqFun`-based `L^p` space whose class does not belong to `L^{p'}`; the
-- ordinary function statement is the immediate representative-level corollary.
/-- For an infinite sigma-finite measure and `1 ≤ p' < p ≤ ∞`, there is a real-valued
almost-everywhere equivalence class in `L^p(μ)` that does not belong to `L^{p'}(μ)`. -/
theorem Lp.exists_mem_not_mem_of_not_isFiniteMeasure {p' p : ENNReal}
    (hp' : 1 ≤ p') (hpp : p' < p) (hμ : ¬ IsFiniteMeasure μ) :
    ∃ f : Ω →ₘ[μ] ℝ, f ∈ Lp ℝ p μ ∧ f ∉ Lp ℝ p' μ := by
  by_cases hp_top : p = ⊤
  · have hp'_ne_top : p' ≠ ⊤ := ne_of_lt (hpp.trans_le le_top)
    -- In the `p = ∞` branch, the constant function `1` is essentially bounded but not in
    -- `L^{p'}` because `μ` is not finite.
    let hOne : MemLp (fun _ : Ω ↦ (1 : ℝ)) ⊤ μ := memLp_top_const (μ := μ) (1 : ℝ)
    let fLp : Lp ℝ ⊤ μ := MemLp.toLp (fun _ : Ω ↦ (1 : ℝ)) hOne
    refine ⟨fLp, ?_, ?_⟩
    · rw [hp_top]
      exact fLp.2
    · intro hconst
      have hfinite : μ Set.univ < ⊤ := by
        have hconst_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) p' μ := by
          exact
            (memLp_congr_ae (MemLp.coeFn_toLp hOne)).1
              ((Lp.mem_Lp_iff_memLp).1 hconst)
        rcases (memLp_const_iff (p := p') (c := (1 : ℝ)) (by positivity) hp'_ne_top).1
            hconst_mem with hzero | hfinite
        · norm_num at hzero
        · exact hfinite
      exact hμ ((MeasureTheory.isFiniteMeasure_iff μ).2 hfinite)
  · have hp_ne_zero : p ≠ 0 := by
      exact ne_of_gt ((lt_of_lt_of_le zero_lt_one hp').trans hpp)
    have hp'_ne_zero : p' ≠ 0 := by
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hp')
    have hp'_ne_top : p' ≠ ⊤ := ne_of_lt (hpp.trans_le le_top)
    -- The finite-`p` branch uses a weighted block function on a strict subsequence of
    -- `spanningSets μ`.
    obtain ⟨β, hβp, hβp'⟩ := exists_separating_exponent hp' hpp hp_top
    obtain ⟨F, hFmono, hFmeas, hFuniv, hFpairwise, hFlarge, hFfinite⟩ :=
      exists_exhaustion_one_lt_measure_disjointed (μ := μ) hμ
    let B : ℕ → Set Ω := disjointed F
    obtain ⟨K, hKmeas, hKfib⟩ := exists_measurable_index_of_countable_cover (F := F) hFmeas hFuniv
    let blockMass : ℕ → ℝ := fun n ↦ (μ (B n)).toReal
    let coeff : ℕ → ℝ := fun n ↦ blockMass n ^ (-(1 / p.toReal)) * (n + 1 : ℝ) ^ (-β)
    let f : Ω → ℝ := fun x ↦ coeff (K x)
    have hp_toReal_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
    have hp'_toReal_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'_ne_zero hp'_ne_top
    have hp'_toReal_lt : p'.toReal < p.toReal :=
      (ENNReal.toReal_lt_toReal hp'_ne_top hp_top).2 hpp
    have hratio_lt_one : p'.toReal / p.toReal < 1 := by
      exact (div_lt_one hp_toReal_pos).2 hp'_toReal_lt
    have hone_sub_pos : 0 < 1 - p'.toReal / p.toReal := by
      exact sub_pos.mpr hratio_lt_one
    have hblockMass_pos : ∀ n, 0 < blockMass n := by
      intro n
      exact ENNReal.toReal_pos (ne_of_gt (lt_trans zero_lt_one (hFlarge n))) (hFfinite n).ne
    have hblockMass_one_lt : ∀ n, 1 < blockMass n := by
      intro n
      exact (ENNReal.toReal_lt_toReal (by simp) (hFfinite n).ne).2 (hFlarge n)
    have hcoeff_nonneg : ∀ n, 0 ≤ coeff n := by
      intro n
      -- Both factors in the coefficient sequence are nonnegative real powers.
      positivity
    have hcoeff_rpow : ∀ q : ℝ, ∀ n,
        coeff n ^ q =
          blockMass n ^ (-(q / p.toReal)) * (n + 1 : ℝ) ^ (-(β * q)) := by
      intro q n
      calc
        coeff n ^ q
            = (blockMass n ^ (-(1 / p.toReal)) * (n + 1 : ℝ) ^ (-β)) ^ q := by
              rfl
        _ = (blockMass n ^ (-(1 / p.toReal))) ^ q * ((n + 1 : ℝ) ^ (-β)) ^ q := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = blockMass n ^ (-(1 / p.toReal) * q) * (n + 1 : ℝ) ^ (-β * q) := by
              rw [← Real.rpow_mul (le_of_lt (hblockMass_pos n)),
                ← Real.rpow_mul (show 0 ≤ (n + 1 : ℝ) by positivity)]
        _ = blockMass n ^ (-(q / p.toReal)) * (n + 1 : ℝ) ^ (-(β * q)) := by
              have hexp : -(1 / p.toReal) * q = -(q / p.toReal) := by ring
              rw [hexp, neg_mul]
    have hcoeff_p : ∀ n : ℕ,
        coeff n ^ p.toReal =
          (blockMass n)⁻¹ * (n + 1 : ℝ) ^ (-(β * p.toReal)) := by
      intro n
      simpa only [div_self hp_toReal_pos.ne', Real.rpow_neg_one] using
        hcoeff_rpow p.toReal n
    have hterm_p : ∀ n : ℕ,
        μ (B n) * ENNReal.ofReal (coeff n ^ p.toReal) =
          ENNReal.ofReal ((n + 1 : ℝ) ^ (-(β * p.toReal))) := by
      intro n
      have hmass_eq : ENNReal.ofReal (blockMass n) = μ (B n) := by
        simp [blockMass, B, (hFfinite n).ne]
      -- The block-mass factor cancels exactly at exponent `p`.
      calc
        μ (B n) * ENNReal.ofReal (coeff n ^ p.toReal)
            = ENNReal.ofReal (blockMass n) * ENNReal.ofReal (coeff n ^ p.toReal) := by
                rw [hmass_eq]
        _ = ENNReal.ofReal (blockMass n * coeff n ^ p.toReal) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ((n + 1 : ℝ) ^ (-(β * p.toReal))) := by
              rw [hcoeff_p n]
              have hcancel :
                  blockMass n * ((blockMass n)⁻¹ * (n + 1 : ℝ) ^ (-(β * p.toReal))) =
                    (n + 1 : ℝ) ^ (-(β * p.toReal)) := by
                rw [← mul_assoc, mul_inv_cancel₀ (hblockMass_pos n).ne', one_mul]
              exact congrArg ENNReal.ofReal hcancel
    have hf_meas : Measurable f := by
      exact (measurable_from_nat (f := coeff)).comp hKmeas
    have hsummable_p :
        Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(β * p.toReal))) := by
      have hs :=
        (Real.summable_one_div_nat_add_rpow 1 (β * p.toReal)).2 hβp
      refine hs.congr ?_
      intro n
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      rw [Real.rpow_neg (le_of_lt hn_pos)]
      simp [one_div, abs_of_pos hn_pos]
    have hmem_f_p : MemLp f p μ := by
      change eLpNorm f p μ < ∞
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp_ne_zero hp_top
        hf_meas.aestronglyMeasurable]
      -- The integrand only depends on `K`, so the shared countable rewrite applies.
      have hnorm_p :
          ∀ x, ‖f x‖ₑ ^ p.toReal = ENNReal.ofReal (coeff (K x) ^ p.toReal) := by
        intro x
        have hnonneg : 0 ≤ coeff (K x) := hcoeff_nonneg (K x)
        calc
          ‖f x‖ₑ ^ p.toReal = (ENNReal.ofReal (coeff (K x))) ^ p.toReal := by
            rw [show f x = coeff (K x) by rfl, Real.enorm_eq_ofReal hnonneg]
          _ = ENNReal.ofReal (coeff (K x) ^ p.toReal) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hnonneg ENNReal.toReal_nonneg]
      calc
        ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ
            = ∫⁻ x, ENNReal.ofReal (coeff (K x) ^ p.toReal) ∂μ := by
                exact lintegral_congr_ae (Filter.Eventually.of_forall hnorm_p)
        _ = ∑' n, μ (B n) * ENNReal.ofReal (coeff n ^ p.toReal) := by
              simpa [f] using
                lintegral_comp_nat_eq_tsum_measure_fibers (B := B) (K := K) hKmeas hKfib
                  (fun n ↦ ENNReal.ofReal (coeff n ^ p.toReal))
        _ = ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℝ) ^ (-(β * p.toReal))) := by
              simp_rw [hterm_p]
        _ < ⊤ := hsummable_p.tsum_ofReal_lt_top
    have hnot_summable_p' :
        ¬ Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(β * p'.toReal))) := by
      intro hs
      have hs' :
          Summable (fun n : ℕ ↦ 1 / |n + (1 : ℝ)| ^ (β * p'.toReal)) := by
        refine hs.congr ?_
        intro n
        have hn_pos : 0 < (n : ℝ) + 1 := by positivity
        rw [Real.rpow_neg (le_of_lt hn_pos)]
        simp [one_div, abs_of_pos hn_pos]
      have : 1 < β * p'.toReal :=
        (Real.summable_one_div_nat_add_rpow 1 (β * p'.toReal)).1 hs'
      linarith
    have hnot_mem_f_p' : ¬ MemLp f p' μ := by
      intro hf_p'
      have hcoeff_p' : ∀ n,
          coeff n ^ p'.toReal =
            blockMass n ^ (-(p'.toReal / p.toReal)) *
              (n + 1 : ℝ) ^ (-(β * p'.toReal)) := by
        intro n
        exact hcoeff_rpow p'.toReal n
      have hterm_p' : ∀ n : ℕ,
          μ (B n) * ENNReal.ofReal (coeff n ^ p'.toReal) =
            ENNReal.ofReal
              (blockMass n ^ (1 - p'.toReal / p.toReal) *
                (n + 1 : ℝ) ^ (-(β * p'.toReal))) := by
        intro n
        have hmass_eq : ENNReal.ofReal (blockMass n) = μ (B n) := by
          simp [blockMass, B, (hFfinite n).ne]
        -- At exponent `p'`, one power of the block mass survives.
        calc
          μ (B n) * ENNReal.ofReal (coeff n ^ p'.toReal)
              = ENNReal.ofReal (blockMass n) * ENNReal.ofReal (coeff n ^ p'.toReal) := by
                  rw [hmass_eq]
          _ = ENNReal.ofReal (blockMass n * coeff n ^ p'.toReal) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal
                (blockMass n ^ (1 - p'.toReal / p.toReal) *
                  (n + 1 : ℝ) ^ (-(β * p'.toReal))) := by
                rw [hcoeff_p' n]
                have hfactor :
                    blockMass n * blockMass n ^ (-(p'.toReal / p.toReal)) =
                      blockMass n ^ (1 - p'.toReal / p.toReal) := by
                  calc
                    blockMass n * blockMass n ^ (-(p'.toReal / p.toReal))
                        = blockMass n ^ (1 : ℝ) * blockMass n ^ (-(p'.toReal / p.toReal)) := by
                            rw [Real.rpow_one]
                    _ = blockMass n ^ (1 - p'.toReal / p.toReal) := by
                          rw [← Real.rpow_add (hblockMass_pos n), sub_eq_add_neg]
                calc
                  ENNReal.ofReal
                      (blockMass n *
                        (blockMass n ^ (-(p'.toReal / p.toReal)) *
                          (n + 1 : ℝ) ^ (-(β * p'.toReal))))
                      =
                        ENNReal.ofReal
                          ((blockMass n * blockMass n ^ (-(p'.toReal / p.toReal))) *
                            (n + 1 : ℝ) ^ (-(β * p'.toReal))) := by
                              rw [← mul_assoc]
                  _ = ENNReal.ofReal
                        (blockMass n ^ (1 - p'.toReal / p.toReal) *
                          (n + 1 : ℝ) ^ (-(β * p'.toReal))) := by
                              rw [hfactor]
      have hterm_p'_lower : ∀ n : ℕ,
          ENNReal.ofReal ((n + 1 : ℝ) ^ (-(β * p'.toReal))) ≤
            μ (B n) * ENNReal.ofReal (coeff n ^ p'.toReal) := by
        intro n
        rw [hterm_p' n]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfactor_ge_one :
            1 ≤ blockMass n ^ (1 - p'.toReal / p.toReal) :=
          Real.one_le_rpow (le_of_lt (hblockMass_one_lt n)) hone_sub_pos.le
        exact le_mul_of_one_le_left (by positivity) hfactor_ge_one
      have hlintegral_p' :
          ∫⁻ x, ‖f x‖ₑ ^ p'.toReal ∂μ =
            ∑' n, μ (B n) * ENNReal.ofReal (coeff n ^ p'.toReal) := by
        -- The same fiberwise rewrite reduces the `p'`-power integral to a countable sum.
        have hnorm_p' :
            ∀ x, ‖f x‖ₑ ^ p'.toReal = ENNReal.ofReal (coeff (K x) ^ p'.toReal) := by
          intro x
          have hnonneg : 0 ≤ coeff (K x) := hcoeff_nonneg (K x)
          calc
            ‖f x‖ₑ ^ p'.toReal = (ENNReal.ofReal (coeff (K x))) ^ p'.toReal := by
              rw [show f x = coeff (K x) by rfl, Real.enorm_eq_ofReal hnonneg]
            _ = ENNReal.ofReal (coeff (K x) ^ p'.toReal) := by
              rw [ENNReal.ofReal_rpow_of_nonneg hnonneg ENNReal.toReal_nonneg]
        calc
          ∫⁻ x, ‖f x‖ₑ ^ p'.toReal ∂μ
              = ∫⁻ x, ENNReal.ofReal (coeff (K x) ^ p'.toReal) ∂μ := by
                  exact lintegral_congr_ae (Filter.Eventually.of_forall hnorm_p')
          _ = ∑' n, μ (B n) * ENNReal.ofReal (coeff n ^ p'.toReal) := by
                simpa [f] using
                  lintegral_comp_nat_eq_tsum_measure_fibers (B := B) (K := K) hKmeas hKfib
                    (fun n ↦ ENNReal.ofReal (coeff n ^ p'.toReal))
      have hsum_lt :
          ∑' n, μ (B n) * ENNReal.ofReal (coeff n ^ p'.toReal) < ⊤ := by
        rw [← hlintegral_p']
        exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp'_ne_zero hp'_ne_top
          hf_p'.aestronglyMeasurable).1 hf_p'.eLpNorm_lt_top
      have hcomparison_lt :
          ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℝ) ^ (-(β * p'.toReal))) < ⊤ := by
        exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_p'_lower) hsum_lt
      have hsummable_p' :
          Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(β * p'.toReal))) := by
        have hweight_nonneg_p' : ∀ n : ℕ, 0 ≤ (n + 1 : ℝ) ^ (-(β * p'.toReal)) := by
          intro n
          positivity
        let weightP' : ℕ → NNReal := fun n ↦
          Real.toNNReal ((n + 1 : ℝ) ^ (-(β * p'.toReal)))
        have hweightP'_eq : ∀ n : ℕ,
            (weightP' n : ENNReal) =
              ENNReal.ofReal ((n + 1 : ℝ) ^ (-(β * p'.toReal))) := by
          intro n
          rfl
        have hcoe_ne_top :
            (∑' n : ℕ, (weightP' n : ENNReal)) ≠ ⊤ := by
          simpa [hweightP'_eq] using hcomparison_lt.ne
        have hsummable_toNNReal :
            Summable (fun n : ℕ ↦ (weightP' n : ℝ)) :=
          (ENNReal.tsum_coe_ne_top_iff_summable_coe).1 hcoe_ne_top
        convert hsummable_toNNReal using 1 with n
        simp [weightP', Real.toNNReal_of_nonneg, hweight_nonneg_p']
      exact hnot_summable_p' hsummable_p'
    let fLp : Lp ℝ p μ := MemLp.toLp f hmem_f_p
    refine ⟨fLp, ?_, ?_⟩
    · exact fLp.2
    · intro hfLp'
      have hf_p' : MemLp f p' μ := by
        exact
          (memLp_congr_ae (MemLp.coeFn_toLp hmem_f_p)).1
            ((Lp.mem_Lp_iff_memLp).1 hfLp')
      exact hnot_mem_f_p' hf_p'

/-- For an infinite sigma-finite measure and `1 ≤ p' < p ≤ ∞`, there is a real-valued
function in `ℒ^p(μ)` that does not belong to `ℒ^{p'}(μ)`. -/
theorem exists_memLp_not_memLp_of_not_isFiniteMeasure {p' p : ENNReal}
    (hp' : 1 ≤ p') (hpp : p' < p) (hμ : ¬ IsFiniteMeasure μ) :
    ∃ f : Ω → ℝ, MemLp f p μ ∧ ¬ MemLp f p' μ := by
  rcases Lp.exists_mem_not_mem_of_not_isFiniteMeasure hp' hpp hμ with
    ⟨f, hf, hf'⟩
  refine ⟨f, (Lp.mem_Lp_iff_memLp).1 hf, ?_⟩
  intro hfp'
  exact hf' <| (Lp.mem_Lp_iff_memLp).2 hfp'

end

namespace Lp

open scoped ENNReal

/-- On a finite measure space, lowering the exponent from `p` to `p'` with `1 ≤ p' ≤ p`
sends a real-valued `L^p` element to the same almost-everywhere equivalence class in `L^{p'}`. -/
@[expose] noncomputable def inclusion {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)] (hp'le : p' ≤ p) :
    Lp ℝ p μ → Lp ℝ p' μ :=
  fun f ↦ ⟨(f : α →ₘ[μ] ℝ), Lp.antitone hp'le f.2⟩

/-- On a finite measure space with `1 ≤ p' ≤ p`, the included `L^{p'}` representative
agrees almost everywhere with the original `L^p` representative. -/
theorem inclusion_ae_eq {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)] (hp'le : p' ≤ p)
    (f : Lp ℝ p μ) : inclusion μ hp'le f =ᵐ[μ] f := by
  simp [inclusion]

/-- The scalar mean of a real `Lᵖ` class for a finite measure and `1 ≤ p` is the integral
of its canonical `L¹` representative divided by the total mass. -/
@[expose] noncomputable def mean {α : Type u} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ENNReal} [Fact (1 ≤ p)] (f : Lp ℝ p μ) : ℝ :=
  (∫ x, inclusion μ (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out) f x ∂μ) /
    (μ Set.univ).toReal

/-- The mean of a real `Lᵖ` class for a finite measure and `1 ≤ p` agrees with
the integral average of its representative. -/
theorem mean_eq_average {α : Type u} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ENNReal} [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    mean f = average μ (⇑f) := by
  rw [mean, average_eq, integral_congr_ae
    (inclusion_ae_eq μ (p' := 1) (show (1 : ENNReal) ≤ p from Fact.out) f)]
  rw [measureReal_def, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- On a finite measure space with `1 ≤ p' ≤ p`, the inclusion of real-valued `L^p` into
`L^{p'}` is the linear inclusion of the corresponding submodules of almost-everywhere classes. -/
@[expose] noncomputable def inclusionLinear {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)] (hp'le : p' ≤ p) :
    Lp ℝ p μ →ₗ[ℝ] Lp ℝ p' μ :=
  Submodule.inclusion (p := LpSubmodule ℝ ℝ p μ) (p' := LpSubmodule ℝ ℝ p' μ) (by
    change Lp ℝ p μ ≤ Lp ℝ p' μ
    exact Lp.antitone hp'le)

/-- The real norm comparison factor for lowering the exponent from `p` to `p'` on a finite
measure space is the total mass raised to `1 / p'.toReal - 1 / p.toReal`, converted to a real. -/
@[expose] noncomputable def inclusionBound {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)] (_hp'le : p' ≤ p) : ℝ :=
  ((μ Set.univ) ^ (1 / p'.toReal - 1 / p.toReal)).toReal

/-- For a finite measure and `1 ≤ p' ≤ p`, the total mass raised to
`1 / p'.toReal - 1 / p.toReal` is finite. -/
theorem inclusionFactor_ne_top {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)] (hp'le : p' ≤ p) :
    μ Set.univ ^ (1 / p'.toReal - 1 / p.toReal) ≠ ∞ := by
  refine (ENNReal.rpow_lt_top_of_nonneg ?_ (measure_lt_top μ Set.univ).ne).ne
  by_cases hp_top : p = ∞
  · simp [hp_top]
  have hp'_ne_top : p' ≠ ∞ := by
    intro hp'_top
    exact hp_top (top_unique (hp'_top ▸ hp'le))
  have hp'_one : 1 ≤ p' := Fact.out
  have hp'_real_pos : 0 < p'.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp'_one).ne' hp'_ne_top
  exact sub_nonneg.mpr <|
    one_div_le_one_div_of_le hp'_real_pos (ENNReal.toReal_mono hp_top hp'le)

/-- On a finite measure space with `1 ≤ p' ≤ p`, the `L^{p'}` norm of the included class
is at most `inclusionBound μ hp'le` times its `L^p` norm. -/
theorem norm_inclusionLinear_le {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)] (hp'le : p' ≤ p)
    (f : Lp ℝ p μ) :
    ‖inclusionLinear μ hp'le f‖ ≤ inclusionBound μ hp'le * ‖f‖ := by
  -- Finiteness of the factor and the source seminorm lets `toReal` preserve the estimate.
  rw [Lp.norm_def, Lp.norm_def, inclusionBound, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono
    (ENNReal.mul_ne_top (inclusionFactor_ne_top μ hp'le) (Lp.eLpNorm_ne_top f)) ?_
  change eLpNorm f p' μ ≤ μ Set.univ ^ (1 / p'.toReal - 1 / p.toReal) * eLpNorm f p μ
  simpa only [mul_comm] using
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp'le (Lp.aestronglyMeasurable f)

/-- On a finite measure space, the inclusion from real-valued `L^p` to `L^{p'}` for
`1 ≤ p' ≤ p` is continuous and linear, with norm bound `inclusionBound μ hp'le`. -/
@[expose] noncomputable def inclusionContinuousLinear {α : Type u} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)]
    (hp'le : p' ≤ p) : Lp ℝ p μ →L[ℝ] Lp ℝ p' μ :=
  LinearMap.mkContinuous (inclusionLinear μ hp'le) (inclusionBound μ hp'le)
    (norm_inclusionLinear_le μ hp'le)

/-- For a finite measure and `1 ≤ p' ≤ p`, the continuous linear inclusion evaluates
to the canonical inclusion of almost-everywhere equivalence classes. -/
@[simp] theorem inclusionContinuousLinear_apply {α : Type u} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)]
    (hp'le : p' ≤ p) (f : Lp ℝ p μ) :
    inclusionContinuousLinear μ hp'le f = inclusion μ hp'le f := rfl

/-- On a finite measure space with `1 ≤ p' ≤ p`, the continuous linear inclusion retains
the underlying almost-everywhere equivalence class. -/
theorem coe_inclusionContinuousLinear {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)] (hp'le : p' ≤ p)
    (f : Lp ℝ p μ) :
    ((inclusionContinuousLinear μ hp'le f : Lp ℝ p' μ) : α →ₘ[μ] ℝ) = (f : α →ₘ[μ] ℝ) :=
  rfl

/-- For a finite measure `μ` and `1 ≤ p' ≤ p`, the canonical inclusion of real-valued
`L^p(μ)` classes into `L^{p'}(μ)` is continuous. -/
theorem continuous_inclusion {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {p' p : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p)] (hp'le : p' ≤ p) :
    Continuous (inclusionContinuousLinear μ hp'le : Lp ℝ p μ → Lp ℝ p' μ) :=
  (inclusionContinuousLinear μ hp'le).continuous

end Lp

end MeasureTheory

end
