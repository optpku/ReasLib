/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomMeasure.Poisson.TimeStrips
public import ReasLib.Probability.Process.Stationary
public import ReasLib.Probability.Process.PathRegularity
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Poisson integrals for subordinators

A Poisson random measure on jump sizes and times defines a cumulative process by
integrating jump sizes over `(0, t]` in the time coordinate. With product intensity
formed from a subordinator Lévy measure and Lebesgue time measure, the integral
is almost surely finite on finite horizons. Its increments are stationary and
independent, and the increment over `(s, t]` has a zero-drift Lévy–Khinchin
representation with Lévy measure `(t - s) • ν`. The paths are almost surely
nondecreasing and right-continuous.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 24.
-/

public section

open MeasureTheory
open scoped ENNReal Topology NNReal

noncomputable section

namespace ProbabilityTheory.PoissonIntegral

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The process obtained by summing the `x`-coordinates of all Poisson points whose time
coordinate lies in `(0, t]`. -/
@[expose]
def processENNReal
    (X : Ω → Measure (NNReal × NNReal)) : NNReal → Ω → ENNReal :=
  fun t ω ↦
    ∫⁻ z : NNReal × NNReal,
      (z.1 : ENNReal) *
        Set.indicator (Set.Ioc (0 : NNReal) t) (fun _ ↦ (1 : ENNReal)) z.2 ∂ X ω

/-- The nonnegative-real process given by converting the extended integral of jump sizes up to
time `t` pointwise with `ENNReal.toNNReal`. The conversion agrees with the original integral
on finite values. -/
@[expose]
def processNNReal
    (X : Ω → Measure (NNReal × NNReal)) : NNReal → Ω → NNReal :=
  fun t ω ↦ (processENNReal X t ω).toNNReal

/-- The time-zero value of the extended Poisson integral process
vanishes. -/
theorem processENNReal_zero
    (X : Ω → Measure (NNReal × NNReal)) (ω : Ω) :
    processENNReal X 0 ω = 0 := by
  -- the interval `(0, 0]` is empty, so the indicator integrand is identically `0`.
  unfold processENNReal
  simp

/-- At a fixed time `t`, the process value is the `x`-integral of the
first-coordinate image of the strip `(0, t]`. -/
theorem processENNReal_eq_lintegral_strip_zero_left
    (X : Ω → Measure (NNReal × NNReal)) (t : NNReal) (ω : Ω) :
    processENNReal X t ω =
      ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X 0 t ω := by
  -- push the strip-restricted random measure forward along `Prod.fst`, then rewrite
  -- the restricted integral as the original integrand multiplied by the strip indicator.
  unfold processENNReal stripFirstCoordinate
  rw [MeasureTheory.lintegral_map measurable_coe_nnreal_ennreal measurable_fst]
  rw [← MeasureTheory.lintegral_indicator
    (MeasurableSet.univ.prod measurableSet_Ioc)]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Set.indicator]

/-- The indicator of `(0, t]` splits into the indicators of `(0, s]`
and `(s, t]` when `s ≤ t`. -/
private theorem indicator_Ioc_zero_eq_add_indicator_strip
    {s t x : NNReal} (hst : s ≤ t) :
    Set.indicator (Set.Ioc (0 : NNReal) t) (fun _ ↦ (1 : ENNReal)) x =
      Set.indicator (Set.Ioc (0 : NNReal) s) (fun _ ↦ (1 : ENNReal)) x +
        Set.indicator (Set.Ioc s t) (fun _ ↦ (1 : ENNReal)) x := by
  -- the interval `(0, t]` is the disjoint union of `(0, s]` and `(s, t]`.
  by_cases hxs : x ∈ Set.Ioc (0 : NNReal) s
  · have hxt : x ∈ Set.Ioc (0 : NNReal) t := ⟨hxs.1, le_trans hxs.2 hst⟩
    have hxstrip : x ∉ Set.Ioc s t := by
      intro hxstrip
      exact not_lt_of_ge hxs.2 hxstrip.1
    simp [Set.indicator, hxs, hxt, hxstrip]
  · by_cases hxstrip : x ∈ Set.Ioc s t
    · have hxt : x ∈ Set.Ioc (0 : NNReal) t := ⟨lt_of_le_of_lt bot_le hxstrip.1, hxstrip.2⟩
      simp [Set.indicator, hxs, hxstrip, hxt]
    · have hxt : x ∉ Set.Ioc (0 : NNReal) t := by
        intro hxt
        have hnotle : ¬ x ≤ s := by
          intro hle
          exact hxs ⟨hxt.1, hle⟩
        exact hxstrip ⟨lt_of_not_ge hnotle, hxt.2⟩
      simp [Set.indicator, hxs, hxstrip, hxt]

/-- The time-`t` Poisson integral splits into the earlier prefix
integral and the strip integral over `(s, t]`. -/
theorem processENNReal_eq_add_stripIntegral
    (X : Ω → Measure (NNReal × NNReal)) {s t : NNReal} (hst : s ≤ t) (ω : Ω) :
    processENNReal X t ω =
      processENNReal X s ω +
        ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω := by
  let g : NNReal × NNReal → ENNReal := fun z ↦
    (z.1 : ENNReal) * Set.indicator (Set.Ioc s t) (fun _ ↦ (1 : ENNReal)) z.2
  have hg : Measurable g := by
    -- the strip integrand is a measurable product of the first coordinate and the
    -- time-strip indicator.
    dsimp [g]
    exact (measurable_coe_nnreal_ennreal.comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd)
  -- rewrite the strip term as an integral over the original measure and then split
  -- the time indicator into the disjoint prefix and strip contributions.
  rw [ProbabilityTheory.lintegral_stripFirstCoordinate X s t ω]
  unfold processENNReal
  rw [← MeasureTheory.lintegral_add_right _ hg]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change
    (z.1 : ENNReal) * Set.indicator (Set.Ioc (0 : NNReal) t) (fun _ ↦ (1 : ENNReal)) z.2 =
      (z.1 : ENNReal) * Set.indicator (Set.Ioc (0 : NNReal) s) (fun _ ↦ (1 : ENNReal)) z.2 +
        g z
  rw [indicator_Ioc_zero_eq_add_indicator_strip hst]
  simp [g, left_distrib]

/-- Once the earlier process value is almost surely finite, the process
increment over `(s, t]` agrees almost surely with the strip integral. -/
theorem increment_ae_eq_stripIntegral
    (P : ProbabilityMeasure Ω) (X : Ω → Measure (NNReal × NNReal))
    {s t : NNReal} (hst : s ≤ t)
    (hsfinite : ∀ᵐ ω ∂(P : Measure Ω), processENNReal X s ω < ∞) :
    ∀ᵐ ω ∂(P : Measure Ω),
      processENNReal X t ω -
          processENNReal X s ω =
        ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω := by
  -- on the almost-sure finite event for the earlier endpoint, subtract the
  -- additive decomposition of the time-`t` integral by cancelling the finite prefix.
  filter_upwards [hsfinite] with ω hω
  exact ENNReal.sub_eq_of_eq_add_rev (ne_of_lt hω)
    (processENNReal_eq_add_stripIntegral X hst ω)

/-- If the jump intensity admits a subordinator Lévy–Khinchin representation, then every fixed
increment of the extended Poisson integral process is finite almost surely. -/
theorem increment_ae_lt_top
    (μ : ProbabilityMeasure NNReal) (α : NNReal) (ν : Measure NNReal)
    (hν : ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν) (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) {s t : NNReal} (hst : s ≤ t) :
    ∀ᵐ ω ∂(P : Measure Ω),
      processENNReal X t ω -
          processENNReal X s ω < ∞ :=
by
  have hsfinite : ∀ᵐ ω ∂(P : Measure Ω), processENNReal X s ω < ∞ := by
    have hstripfinite :
        ∀ᵐ ω ∂(P : Measure Ω),
          (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X 0 s ω) < ∞ :=
      stripPoissonIntegral_ae_lt_top μ α ν hν P X hX bot_le
    -- the left endpoint is the zero-left strip integral `(0, s]`.
    simpa [processENNReal_eq_lintegral_strip_zero_left] using
      hstripfinite
  have hstripfinite :
      ∀ᵐ ω ∂(P : Measure Ω),
        (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞ :=
    stripPoissonIntegral_ae_lt_top μ α ν hν P X hX hst
  have hEq :
      ∀ᵐ ω ∂(P : Measure Ω),
        processENNReal X t ω -
            processENNReal X s ω =
          ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω :=
    increment_ae_eq_stripIntegral P X hst hsfinite
  -- on the full-measure event where the increment equals the strip integral, the
  -- strip finiteness theorem gives the desired finiteness of the increment.
  filter_upwards [hEq, hstripfinite] with ω hEqω hstripω
  simpa [hEqω] using hstripω

/-- If the jump intensity admits a subordinator Lévy–Khinchin representation, then the extended
Poisson integral at each fixed natural time is finite almost surely. -/
theorem nat_ae_lt_top
    (μ : ProbabilityMeasure NNReal) (α : NNReal) (ν : Measure NNReal)
    (hν : ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν) (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) (n : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      processENNReal X (n : NNReal) ω < ∞ := by
  have hstripfinite :
      ∀ᵐ ω ∂(P : Measure Ω),
        processENNReal X n ω -
            processENNReal X 0 ω < ∞ :=
    increment_ae_lt_top μ α ν hν P X hX bot_le
  -- specialize the increment finiteness theorem to the interval `[0, n]` and
  -- simplify the left endpoint by the time-zero identity.
  simpa [processENNReal_zero] using
    hstripfinite

/-- Almost-sure finiteness at all natural times upgrades to all times by
monotonicity of the sample paths. -/
theorem ae_lt_top_of_nat
    (P : ProbabilityMeasure Ω) (X : Ω → Measure (NNReal × NNReal))
    (hnat :
      ∀ᵐ ω ∂(P : Measure Ω), ∀ n : ℕ,
        processENNReal X (n : NNReal) ω < ∞) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : NNReal,
      processENNReal X t ω < ∞ := by
  -- each path is monotone, so every time `t` is bounded above by the next
  -- integer time and therefore inherits its finiteness there.
  filter_upwards [hnat] with ω hω t
  let n : ℕ := Nat.ceil (t : ℝ)
  have htle : t ≤ (n : NNReal) := by
    exact_mod_cast Nat.le_ceil (t : ℝ)
  have hmono :
      processENNReal X t ω ≤
        processENNReal X (n : NNReal) ω := by
    -- enlarge the time strip from `(0, t]` to `(0, n]` pointwise inside the
    -- defining nonnegative integral.
    unfold processENNReal
    refine lintegral_mono fun z ↦ ?_
    have hsubset : Set.Ioc (0 : NNReal) t ⊆ Set.Ioc (0 : NNReal) (n : NNReal) := by
      intro x hx
      exact ⟨hx.1, le_trans hx.2 htle⟩
    have hindicator :
        Set.indicator (Set.Ioc (0 : NNReal) t) (fun _ ↦ (1 : ENNReal)) z.2 ≤
          Set.indicator (Set.Ioc (0 : NNReal) (n : NNReal)) (fun _ ↦ (1 : ENNReal)) z.2 := by
      by_cases hz_t : z.2 ∈ Set.Ioc (0 : NNReal) t
      · have hz_n : z.2 ∈ Set.Ioc (0 : NNReal) (n : NNReal) := hsubset hz_t
        simp [Set.indicator, hz_t, hz_n]
      · by_cases hz_n : z.2 ∈ Set.Ioc (0 : NNReal) (n : NNReal)
        · simp [Set.indicator, hz_t, hz_n]
        · simp [Set.indicator, hz_t, hz_n]
    simpa [mul_comm] using mul_le_mul_left hindicator (z.1 : ENNReal)
  exact lt_of_le_of_lt hmono (hω n)

/-- On the almost-sure finite event supplied by the Poisson construction, coercing the
nonnegative-real process back to `ENNReal` recovers the underlying extended integral. -/
theorem processNNReal_ae_coe_eq
    (μ : ProbabilityMeasure NNReal) (α : NNReal) (ν : Measure NNReal)
    (hν : ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν) (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : NNReal,
      (processNNReal X t ω : ENNReal) =
        processENNReal X t ω :=
by
  -- first collect almost-sure finiteness at every natural time, then use the
  -- monotone-path companion to extend finiteness to all `t`.
  have hnat :
      ∀ᵐ ω ∂(P : Measure Ω), ∀ n : ℕ,
        processENNReal X (n : NNReal) ω < ∞ := by
    exact ae_all_iff.2 fun n ↦
      nat_ae_lt_top μ α ν hν P X hX n
  have hall :
      ∀ᵐ ω ∂(P : Measure Ω), ∀ t : NNReal,
        processENNReal X t ω < ∞ :=
    ae_lt_top_of_nat P X hnat
  filter_upwards [hall] with ω hω t
  -- on the full-measure finite event, `ENNReal.coe_toNNReal` removes the coercion
  -- introduced in the `NNReal` companion definition.
  simpa [processNNReal] using
    ENNReal.coe_toNNReal (ne_of_lt (hω t))

/-- If the jump intensity admits a subordinator Lévy–Khinchin representation, then applying
`toNNReal` to an extended process increment or to its strip integral agrees almost surely. -/
theorem incrementToNNReal_ae_eq_stripIntegral
    (μ : ProbabilityMeasure NNReal) (α : NNReal) (ν : Measure NNReal)
    (hν : ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν) (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) {s t : NNReal} (hst : s ≤ t) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (processENNReal X t ω -
          processENNReal X s ω).toNNReal =
        ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω).toNNReal) := by
  have hsfinite : ∀ᵐ ω ∂(P : Measure Ω), processENNReal X s ω < ∞ := by
    have hstripfinite :
        ∀ᵐ ω ∂(P : Measure Ω),
          (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X 0 s ω) < ∞ :=
      stripPoissonIntegral_ae_lt_top μ α ν hν P X hX bot_le
    -- normalize the left endpoint to the zero-left strip integral.
    simpa [processENNReal_eq_lintegral_strip_zero_left] using
      hstripfinite
  have hEq :
      ∀ᵐ ω ∂(P : Measure Ω),
        processENNReal X t ω -
            processENNReal X s ω =
          ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω :=
    increment_ae_eq_stripIntegral P X hst hsfinite
  -- once the `ENNReal` increment identity is available almost surely, apply
  -- `toNNReal` on both sides on that same full-measure event.
  filter_upwards [hEq] with ω hEqω
  simpa [hEqω]

/-- If the jump intensity admits a subordinator Lévy–Khinchin representation, then the increment
of the nonnegative-real process agrees almost surely with the converted strip integral. -/
theorem processNNReal_increment_ae_eq_stripIntegral
    (μ : ProbabilityMeasure NNReal) (α : NNReal) (ν : Measure NNReal)
    (hν : ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν) (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) {s t : NNReal} (hst : s ≤ t) :
    ∀ᵐ ω ∂(P : Measure Ω),
      processNNReal X t ω -
          processNNReal X s ω =
        ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω).toNNReal) := by
  have hstrip :
      ∀ᵐ ω ∂(P : Measure Ω),
        (processENNReal X t ω -
            processENNReal X s ω).toNNReal =
          ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω).toNNReal) :=
    incrementToNNReal_ae_eq_stripIntegral
      μ α ν hν P X hX hst
  have hsfinite :
      ∀ᵐ ω ∂(P : Measure Ω), processENNReal X s ω < ∞ := by
    have hstripfinite :
        ∀ᵐ ω ∂(P : Measure Ω),
          (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X 0 s ω) < ∞ :=
      stripPoissonIntegral_ae_lt_top μ α ν hν P X hX bot_le
    -- reuse the zero-left strip normalization for the left endpoint finiteness.
    simpa [processENNReal_eq_lintegral_strip_zero_left] using
      hstripfinite
  -- rewrite the `NNReal` increment as the `toNNReal` of the `ENNReal` increment,
  -- then invoke the strip-normalization bridge proved just above.
  filter_upwards [hstrip, hsfinite] with ω hstripω hsfiniteω
  rw [processNNReal, processNNReal,
    ← ENNReal.toNNReal_sub (ne_of_lt hsfiniteω)]
  exact hstripω

/-- Increments of the nonnegative-real Poisson integral process along a monotone time grid
are independent when the jump intensity admits a subordinator Lévy–Khinchin representation. -/
theorem processNNReal_increment_iIndepFun
    (μ : ProbabilityMeasure NNReal) (α : NNReal) (ν : Measure NNReal)
    (hν : ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν) (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X)
    (τ : ℕ → NNReal) (hτ : Monotone τ) :
    iIndepFun
      (fun i ω ↦
        processNNReal X (τ (i + 1)) ω -
          processNNReal X (τ i) ω)
      (P : Measure Ω) := by
  have hstrip :
      iIndepFun
        (fun i ω ↦
          ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X (τ i) (τ (i + 1)) ω).toNNReal))
        (P : Measure Ω) :=
    stripPoissonIntegral_toNNReal_iIndepFun_of_monotoneTimes P ν X hX τ hτ
  have htransport :
      ∀ i,
        (fun ω ↦
          ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X (τ i) (τ (i + 1)) ω).toNNReal)) =ᵐ[
            (P : Measure Ω)]
          (fun ω ↦
            processNNReal X (τ (i + 1)) ω -
              processNNReal X (τ i) ω) := by
    intro i
    -- each actual increment already agrees almost surely with the corresponding
    -- strip integral on that fixed time window.
    exact Filter.EventuallyEq.symm <|
      (processNNReal_increment_ae_eq_stripIntegral
        μ α ν hν P X hX (hτ (Nat.le_succ i)))
  -- independence is stable under coordinatewise almost-sure replacement.
  exact hstrip.congr htransport

/-- The increments of the Poisson integral process, viewed in `NNReal` via the almost-sure
finiteness bridge, have the subordinator Lévy–Khinchin law with zero drift and Lévy measure
`((t - s : NNReal) : ENNReal) • ν`. -/
theorem increment_hasLevyKhinchinRepresentation
    (ν : Measure NNReal)
    (hν : ∃ μ : ProbabilityMeasure NNReal, ∃ α : NNReal,
      ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν)
    (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) {s t : NNReal}
    (hst : s ≤ t) :
    ∃ μst : ProbabilityMeasure NNReal,
      HasLaw
        (fun ω ↦
          (processENNReal X t ω -
            processENNReal X s ω).toNNReal)
        (μst : Measure NNReal) (P : Measure Ω) ∧
      ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μst 0 (((t - s : NNReal) : ENNReal) • ν) := by
  rcases hν with ⟨μ, α, hrep⟩
  let stripIntegralToNNReal : Ω → NNReal := fun ω ↦
    ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω).toNNReal)
  have hstripIntegralToNNReal_meas : Measurable stripIntegralToNNReal := by
    have hstrip_meas :
        Measurable (fun ω ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) :=
      (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
        (stripFirstCoordinate_measurable X hX.1.measurable s t)
    -- the strip integral is a measurable `ENNReal` random variable, and
    -- `ENNReal.toNNReal` produces the finite-valued bridge used in the law statement.
    exact ENNReal.measurable_toNNReal.comp hstrip_meas
  let μst : ProbabilityMeasure NNReal :=
    ProbabilityMeasure.mapAEMeasurable P hstripIntegralToNNReal_meas.aemeasurable
  have hLawStrip :
      HasLaw stripIntegralToNNReal (μst : Measure NNReal) (P : Measure Ω) := by
    refine ⟨hstripIntegralToNNReal_meas.aemeasurable, ?_⟩
    rfl
  have hIncEq :
      (fun ω ↦
        (processENNReal X t ω -
          processENNReal X s ω).toNNReal) =ᵐ[(P : Measure Ω)]
        stripIntegralToNNReal :=
    incrementToNNReal_ae_eq_stripIntegral
      μ α ν hrep P X hX hst
  have hLawInc :
      HasLaw
        (fun ω ↦
          (processENNReal X t ω -
            processENNReal X s ω).toNNReal)
        (μst : Measure NNReal) (P : Measure Ω) :=
    hLawStrip.congr hIncEq
  have hfinite_ae :
      ∀ᵐ ω ∂(P : Measure Ω),
        (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞ :=
    stripPoissonIntegral_ae_lt_top μ α ν hrep P X hX hst
  have hfinite_set_meas :
      MeasurableSet
        {ω | (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞} := by
    have hstrip_meas :
        Measurable (fun ω ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) :=
      (Measure.measurable_lintegral measurable_coe_nnreal_ennreal).comp
        (stripFirstCoordinate_measurable X hX.1.measurable s t)
    exact measurableSet_lt hstrip_meas measurable_const
  have hfinite :
      (P : Measure Ω)
        {ω | (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω) < ∞} = 1 :=
    (mem_ae_iff_prob_eq_one hfinite_set_meas).1 hfinite_ae
  refine ⟨μst, hLawInc, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · -- the scaled Lévy measure keeps zero mass at the origin because the base Lévy
    -- measure already satisfies that condition.
    simp [hrep.1]
  · -- the truncated first-moment condition is preserved under nonnegative scalar
    -- multiplication of the Lévy measure.
    exact hrep.2.1.smul_measure (by simp)
  · intro u
    let stripExponent : ℝ := ∫ x : NNReal,
      (1 - Real.exp (-((u : ℝ) * (x : ℝ)))) ∂ ((((t - s : NNReal) : ENNReal) • ν))
    have hkernel_meas :
        AEStronglyMeasurable
          (fun x : NNReal ↦ Real.exp (-((u : ℝ) * (x : ℝ))))
          (μst : Measure NNReal) := by
      have hmeas : Measurable (fun x : NNReal ↦ Real.exp (-((u : ℝ) * (x : ℝ)))) := by
        fun_prop
      exact hmeas.aestronglyMeasurable
    have hLaplaceMap :
        ∫ x : NNReal, Real.exp (-((u : ℝ) * (x : ℝ))) ∂(μst : Measure NNReal) =
          ∫ ω, Real.exp (-((u : ℝ) * (stripIntegralToNNReal ω : ℝ))) ∂(P : Measure Ω) := by
      symm
      exact hLawStrip.integral_comp hkernel_meas
    have hLaplaceStrip :
        ∫ x : NNReal, Real.exp (-((u : ℝ) * (x : ℝ))) ∂(μst : Measure NNReal) =
          Real.exp (-stripExponent) := by
      calc
        ∫ x : NNReal, Real.exp (-((u : ℝ) * (x : ℝ))) ∂(μst : Measure NNReal)
            = ∫ ω, Real.exp (-((u : ℝ) * (stripIntegralToNNReal ω : ℝ))) ∂(P : Measure Ω) :=
              hLaplaceMap
        _ = ∫ ω,
              Real.exp (-((u : ℝ) *
                (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω).toReal)) ∂
              (P : Measure Ω) := by
                simpa [stripIntegralToNNReal, ENNReal.coe_toNNReal_eq_toReal]
        _ = Real.exp
              (∫ x : NNReal, (Real.exp (-((u : ℝ) * (x : ℝ))) - 1) ∂
                ((((t - s : NNReal) : ENNReal) • ν))) := by
                  simpa using stripPoissonIntegral_laplaceFormula P ν X hX hst hfinite u
        _ = Real.exp (-stripExponent) := by
              congr 1
              calc
                ∫ x : NNReal, (Real.exp (-((u : ℝ) * (x : ℝ))) - 1) ∂
                    ((((t - s : NNReal) : ENNReal) • ν))
                    = ∫ x : NNReal, -(1 - Real.exp (-((u : ℝ) * (x : ℝ)))) ∂
                        ((((t - s : NNReal) : ENNReal) • ν)) := by
                          refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
                          ring
                _ = -stripExponent := by
                      rw [integral_neg]
    -- the strip Laplace formula is now expressed exactly as `exp (-stripExponent)`,
    -- so one `log` rewrite yields the required Bernstein identity with zero drift.
    rw [MeasureTheory.ProbabilityMeasure.nnrealNegLogLaplace, hLaplaceStrip, Real.log_exp]
    simp [stripExponent]

/-- The finite-valued Poisson integral process has stationary increment
laws because equal-length time strips have the same strip-integral law. -/
theorem hasStationaryIncrementLaws
    (ν : Measure NNReal)
    (hν : ∃ μ : ProbabilityMeasure NNReal, ∃ α : NNReal,
      ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν)
    (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) :
    HasStationaryIncrementLaws (processNNReal X)
      (P : Measure Ω) := by
  rcases hν with ⟨μ, α, hrep⟩
  intro r s t
  let left : Ω → NNReal := fun ω ↦
    processNNReal X ((s + t) + r) ω -
      processNNReal X (t + r) ω
  let leftStrip : Ω → NNReal := fun ω ↦
    ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X (t + r) ((s + t) + r) ω).toNNReal)
  let right : Ω → NNReal := fun ω ↦
    processNNReal X (s + r) ω -
      processNNReal X r ω
  let rightStrip : Ω → NNReal := fun ω ↦
    ((∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X r (s + r) ω).toNNReal)
  have hprocNN_meas : ∀ u : NNReal, Measurable (processNNReal X u) := by
    intro u
    have hprocENN_meas : Measurable (processENNReal X u) := by
      unfold processENNReal
      exact
        ((Measure.measurable_lintegral
            ((measurable_coe_nnreal_ennreal.comp measurable_fst).mul
              ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd))).comp
          hX.1.measurable)
    -- apply `ENNReal.toNNReal` only after recording measurability of the source
    -- extended integral.
    exact ENNReal.measurable_toNNReal.comp hprocENN_meas
  have hleft_meas : AEMeasurable left (P : Measure Ω) := by
    exact ((hprocNN_meas _).sub (hprocNN_meas _)).aemeasurable
  have hright_meas : AEMeasurable right (P : Measure Ω) := by
    exact ((hprocNN_meas _).sub (hprocNN_meas _)).aemeasurable
  have hstLeftBase : t + r ≤ (s + t) + r := by
    have hst' : t ≤ s + t := by
      simpa [add_comm] using (le_add_of_nonneg_left s.2 : t ≤ s + t)
    simpa [add_assoc] using add_le_add_right hst' r
  have hstRightBase : r ≤ s + r := by
    simpa [add_comm] using (le_add_of_nonneg_left s.2 : r ≤ s + r)
  have hleft_eq : left =ᵐ[(P : Measure Ω)] leftStrip := by
    exact processNNReal_increment_ae_eq_stripIntegral μ α ν hrep P X hX hstLeftBase
  have hright_eq : right =ᵐ[(P : Measure Ω)] rightStrip := by
    exact processNNReal_increment_ae_eq_stripIntegral μ α ν hrep P X hX hstRightBase
  have hstrip_id :
      IdentDistrib
        (fun ω ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X (t + r) ((s + t) + r) ω)
        (fun ω ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X r (s + r) ω)
        (P : Measure Ω) (P : Measure Ω) := by
    refine stripPoissonIntegral_identDistrib_of_sameLength P ν X hX hstLeftBase hstRightBase ?_
    calc
      ((s + t) + r) - (t + r) = s := by
        apply tsub_eq_of_eq_add_rev
        abel
      _ = (s + r) - r := by
        symm
        apply tsub_eq_of_eq_add_rev
        abel
  have hstrip_toNNReal :
      IdentDistrib leftStrip rightStrip (P : Measure Ω) (P : Measure Ω) := by
    exact hstrip_id.comp ENNReal.measurable_toNNReal
  exact
    (IdentDistrib.of_ae_eq hleft_meas hleft_eq).trans <|
      hstrip_toNNReal.trans <|
        (IdentDistrib.of_ae_eq hright_meas hright_eq).symm

/-- If `X` is a Poisson point process with intensity `ν ⊗ λ` and `ν` is the Lévy
measure of a subordinator, then the finite-valued Poisson stochastic integral process has
stationary independent increments. -/
theorem hasStationaryIndependentIncrements
    (ν : Measure NNReal)
    (hν : ∃ μ : ProbabilityMeasure NNReal, ∃ α : NNReal,
      ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν)
    (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) :
    HasStationaryIndependentIncrements (processNNReal X)
      (P : Measure Ω) := by
  rcases hν with ⟨μ, α, hrep⟩
  refine ⟨?_, hasStationaryIncrementLaws ν ⟨μ, α, hrep⟩ P X hX⟩
  refine ProbabilityTheory.HasIndepIncrements.of_nat ?_
  intro t ht _
  -- the independent-increments owner reduces to monotone nat grids, and on each
  -- such grid the actual increments are the a.e. transport of the strip-integral family.
  exact
    processNNReal_increment_iIndepFun
      μ α ν hrep P X hX t ht

/-- The pathwise weighted time measure records the `x`-mass of the
space-time points by their time coordinate. -/
private def weightedTimeMeasure
    (X : Ω → Measure (NNReal × NNReal)) (ω : Ω) : Measure NNReal :=
  Measure.map Prod.snd ((X ω).withDensity fun z ↦ (z.1 : ℝ≥0∞))

/-- The weighted time measure of `(s, t]` is exactly the strip
integral over that time window. -/
private theorem weightedTimeMeasure_Ioc_eq_stripIntegral
    (X : Ω → Measure (NNReal × NNReal)) (ω : Ω) (s t : NNReal) :
    weightedTimeMeasure X ω (Set.Ioc s t) =
      ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω := by
  -- rewrite the weighted pushforward mass as the original weighted integral over
  -- the time strip, then identify that with the established strip-integral formula.
  calc
    weightedTimeMeasure X ω (Set.Ioc s t)
        = ∫⁻ z in (Set.univ : Set NNReal) ×ˢ Set.Ioc s t, (z.1 : ENNReal) ∂ X ω := by
            rw [weightedTimeMeasure, Measure.map_apply measurable_snd measurableSet_Ioc]
            have hpre :
                Prod.snd ⁻¹' Set.Ioc s t = (Set.univ : Set NNReal) ×ˢ Set.Ioc s t := by
              ext z
              simp
            rw [hpre]
            exact MeasureTheory.withDensity_apply _ (MeasurableSet.univ.prod measurableSet_Ioc)
    _ =
        ∫⁻ z : NNReal × NNReal,
          (z.1 : ENNReal) *
            Set.indicator (Set.Ioc s t) (fun _ ↦ (1 : ENNReal)) z.2 ∂ X ω := by
              rw [← MeasureTheory.lintegral_indicator
                (MeasurableSet.univ.prod measurableSet_Ioc)]
              refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
              simp [Set.indicator]
    _ = ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X s t ω := by
          symm
          exact ProbabilityTheory.lintegral_stripFirstCoordinate X s t ω

/-- A finite horizon above `t` forces the weighted strip tail to vanish
when the right endpoint decreases to `t`. -/
private theorem stripTail_tendstoZero_of_exists_lt_top
    (X : Ω → Measure (NNReal × NNReal)) {ω : Ω} {t : NNReal}
    (hfinite : ∃ u : NNReal, t < u ∧ processENNReal X u ω < ∞) :
    Filter.Tendsto
      (fun s : NNReal ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t s ω)
      (nhdsWithin t (Set.Ioi t)) (nhds 0) := by
  rcases hfinite with ⟨u, htu, hu_fin⟩
  let ρ : Measure NNReal := weightedTimeMeasure X ω
  have hρ_finite : ρ (Set.Ioc t u) < ∞ := by
    have htail_le :
        ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t u ω ≤
          processENNReal X u ω := by
      calc
        ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t u ω
            ≤ processENNReal X t ω +
                ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t u ω := by
                  exact le_add_of_nonneg_left bot_le
        _ = processENNReal X u ω := by
              symm
              exact
                processENNReal_eq_add_stripIntegral X
                  (le_of_lt htu) ω
    have htail_fin :
        ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t u ω < ∞ :=
      lt_of_le_of_lt htail_le hu_fin
    simpa [ρ] using
      (weightedTimeMeasure_Ioc_eq_stripIntegral X ω t u).trans_lt htail_fin
  have htail_sub :
      Filter.Tendsto
        (fun s : Set.Ioi t ↦ ρ (Set.Ioc t (s : NNReal)))
        Filter.atBot
        (nhds (ρ (⋂ s : Set.Ioi t, Set.Ioc t (s : NNReal)))) := by
    refine MeasureTheory.tendsto_measure_iInter_atBot ?_ ?_ ?_
    · intro s
      exact measurableSet_Ioc.nullMeasurableSet
    · intro a b hab
      exact Set.Ioc_subset_Ioc_right hab
    · exact ⟨⟨u, htu⟩, ne_of_lt hρ_finite⟩
  have hInter_empty : (⋂ s : Set.Ioi t, Set.Ioc t (s : NNReal)) = (∅ : Set NNReal) := by
    ext z
    constructor
    · intro hz
      simp only [Set.mem_iInter, Set.mem_Ioc] at hz
      have htz : t < z := (hz ⟨u, htu⟩).1
      obtain ⟨s, hts, hsz⟩ := exists_between htz
      exact (not_le_of_gt hsz) (hz ⟨s, hts⟩).2
    · intro hz
      simp at hz
  have htail_right :
      Filter.Tendsto (fun s : NNReal ↦ ρ (Set.Ioc t s)) (nhdsWithin t (Set.Ioi t)) (nhds 0) := by
    rw [hInter_empty, measure_empty] at htail_sub
    exact (tendsto_comp_coe_Ioi_atBot (f := fun s : NNReal ↦ ρ (Set.Ioc t s)) (a := t)).1
      htail_sub
  -- replace the weighted time-measure tail by the strip integral itself.
  refine Filter.Tendsto.congr' ?_ htail_right
  exact Filter.Eventually.of_forall fun s ↦
    weightedTimeMeasure_Ioc_eq_stripIntegral X ω t s

/-- A finite horizon above `t` forces right continuity of the
extended strip-integral process at `t`. -/
theorem processENNReal_rightContinuous_of_exists_lt_top
    (X : Ω → Measure (NNReal × NNReal)) {ω : Ω} {t : NNReal}
    (hfinite : ∃ u : NNReal, t < u ∧ processENNReal X u ω < ∞) :
    ContinuousWithinAt
      (fun s : NNReal ↦ processENNReal X s ω)
      (Set.Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have htail_zero :
      (∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t t ω) = 0 := by
    -- the degenerate strip `(t, t]` is empty.
    rw [ProbabilityTheory.lintegral_stripFirstCoordinate X t t ω]
    simp
  have htail :
      Filter.Tendsto
        (fun s : NNReal ↦ ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t s ω)
        (nhdsWithin t (Set.Ioi t)) (nhds 0) :=
    stripTail_tendstoZero_of_exists_lt_top X hfinite
  have hsum :
      ContinuousWithinAt
        (fun s : NNReal ↦
          processENNReal X t ω +
            ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t s ω)
        (Set.Ioi t) t := by
    -- add the constant left-endpoint mass back to the vanishing tail.
    simpa [ContinuousWithinAt, htail_zero] using
      htail.const_add (processENNReal X t ω)
  have hEq :
      (fun s : NNReal ↦ processENNReal X s ω) =ᶠ[
        nhdsWithin t (Set.Ioi t)]
        (fun s : NNReal ↦
          processENNReal X t ω +
            ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t s ω) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin ?_
    intro s hs
    exact processENNReal_eq_add_stripIntegral X hs.le ω
  have hEq_t :
      processENNReal X t ω =
        processENNReal X t ω +
          ∫⁻ x, (x : ENNReal) ∂ stripFirstCoordinate X t t ω := by
    simpa [htail_zero]
  exact hsum.congr_of_eventuallyEq hEq hEq_t

/-- If the jump intensity admits a subordinator Lévy–Khinchin representation, then the
nonnegative-real Poisson integral process has almost surely right-continuous sample paths. -/
theorem ae_rightContinuousPaths
    (ν : Measure NNReal)
    (hν : ∃ μ : ProbabilityMeasure NNReal, ∃ α : NNReal,
      ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν)
    (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ t : NNReal,
      ContinuousWithinAt
        (fun s : NNReal ↦ processNNReal X s ω)
        (Set.Ici t) t := by
  rcases hν with ⟨μ, α, hrep⟩
  have hcoe :
      ∀ᵐ ω ∂(P : Measure Ω), ∀ t : NNReal,
        (processNNReal X t ω : ENNReal) =
          processENNReal X t ω :=
    processNNReal_ae_coe_eq μ α ν hrep P X hX
  filter_upwards [hcoe] with ω hω t
  have hfinite :
      ∃ u : NNReal, t < u ∧ processENNReal X u ω < ∞ := by
    refine ⟨t + 1, by simpa, ?_⟩
    -- on the full-measure coercion event, every deterministic time value of the
    -- `ENNReal` process is already finite.
    rw [← hω (t + 1)]
    exact ENNReal.coe_lt_top
  have hcontENN :
      ContinuousWithinAt
        (fun s : NNReal ↦ processENNReal X s ω)
        (Set.Ici t) t :=
    processENNReal_rightContinuous_of_exists_lt_top X hfinite
  have hfinite_t : processENNReal X t ω ≠ ∞ := by
    rw [← hω t]
    exact ENNReal.coe_ne_top
  -- The extended integral is finite at the limit time, where `toNNReal` is continuous.
  change Filter.Tendsto (fun s : NNReal ↦ (processENNReal X s ω).toNNReal)
    (nhdsWithin t (Set.Ici t)) (nhds (processENNReal X t ω).toNNReal)
  exact (ENNReal.tendsto_toNNReal hfinite_t).comp hcontENN

/-- If every path admits a finite horizon above every time, then the
extended Poisson integral process has right-continuous sample paths. -/
theorem hasRightContinuousPaths_of_finiteHorizons
    (ν : Measure NNReal) (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X)
    (hfinitePath :
      ∀ ω : Ω, ∀ t : NNReal,
        ∃ u : NNReal, t < u ∧ processENNReal X u ω < ∞) :
    HasRightContinuousPaths (processENNReal X) :=
by
  intro ω t
  -- this helper is now the direct pathwise wrapper around the finite-horizon
  -- continuity owner proved above.
  exact
    processENNReal_rightContinuous_of_exists_lt_top X
      (hfinitePath ω t)

/-- If the jump intensity admits a subordinator Lévy–Khinchin representation, then the
nonnegative-real Poisson integral process has almost surely monotone sample paths. -/
theorem ae_monotone
    (ν : Measure NNReal)
    (hν : ∃ μ : ProbabilityMeasure NNReal, ∃ α : NNReal,
      ProbabilityMeasure.HasSubordinatorLevyKhinchinRepresentation μ α ν)
    (P : ProbabilityMeasure Ω)
    (X : Ω → Measure (NNReal × NNReal))
    (hX : ProbabilityTheory.IsPoissonPointProcess
      (ν.prod MeasureTheory.nnrealLebesgue) P X) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Monotone (fun t : NNReal ↦ processNNReal X t ω) :=
by
  rcases hν with ⟨μ, α, hrep⟩
  have hcoe :
      ∀ᵐ ω ∂(P : Measure Ω), ∀ t : NNReal,
        (processNNReal X t ω : ENNReal) =
          processENNReal X t ω :=
    processNNReal_ae_coe_eq μ α ν hrep P X hX
  filter_upwards [hcoe] with ω hω
  intro s t hst
  exact ENNReal.coe_le_coe.mp <| by
    rw [hω s, hω t]
    -- enlarging the time strip from `(0, s]` to `(0, t]` only increases the
    -- pointwise indicator in the defining nonnegative integral.
    unfold processENNReal
    refine lintegral_mono fun z ↦ ?_
    have hsubset : Set.Ioc (0 : NNReal) s ⊆ Set.Ioc (0 : NNReal) t := by
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hst⟩
    have hindicator :
        Set.indicator (Set.Ioc (0 : NNReal) s) (fun _ ↦ (1 : ENNReal)) z.2 ≤
          Set.indicator (Set.Ioc (0 : NNReal) t) (fun _ ↦ (1 : ENNReal)) z.2 := by
      by_cases hz_s : z.2 ∈ Set.Ioc (0 : NNReal) s
      · have hz_t : z.2 ∈ Set.Ioc (0 : NNReal) t := hsubset hz_s
        simp [Set.indicator, hz_s, hz_t]
      · by_cases hz_t : z.2 ∈ Set.Ioc (0 : NNReal) t
        · simp [Set.indicator, hz_s, hz_t]
        · simp [Set.indicator, hz_s, hz_t]
    simpa [mul_comm] using mul_le_mul_left hindicator (z.1 : ENNReal)

end ProbabilityTheory.PoissonIntegral
