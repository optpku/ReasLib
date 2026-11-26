module

public import Mathlib.Probability.Martingale.Convergence
public import ReasLib.Probability.Process.Filtration
import ReasLib.Probability.Martingale.Basic
import ReasLib.MeasureTheory.Integral.Scheffe

open Filter ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace MeasureTheory

open Filtration

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {μ : Measure Ω}
variable {X : ℕ → Ω → ℝ}

/-- Pointwise negation preserves uniform integrability in `L¹`. -/
private theorem uniformIntegrable_neg
    (hUI : UniformIntegrable X 1 μ) :
    UniformIntegrable (-X) 1 μ := by
  rcases hUI with ⟨hX_meas, hX_unif, hX_bdd⟩
  rcases hX_bdd with ⟨C, hC⟩
  refine ⟨fun n ↦ (hX_meas n).neg, hX_unif.neg, ⟨C, fun n ↦ ?_⟩⟩
  simpa using hC n

/-- The negated limit process of the negated sequence is strongly measurable with
respect to the supremum of the filtration. -/
public theorem Filtration.stronglyMeasurable_neg_limitProcess :
    StronglyMeasurable[⨆ n, ℱ n] (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) := by
  have h_limit : StronglyMeasurable[⨆ n, ℱ n] (ℱ.limitProcess (-X) μ) :=
    stronglyMeasurable_limitProcess
  change StronglyMeasurable[⨆ n, ℱ n] (-(ℱ.limitProcess (-X) μ))
  exact h_limit.neg

variable [IsFiniteMeasure μ]

/-- For a pointwise nonnegative real-valued discrete-time martingale on a finite measure space,
the expectation of its canonical almost-sure limit equals the initial expectation if and only if
the martingale is uniformly integrable in `L¹`.

Constant martingale expectations give a uniform `L¹` bound and hence almost-sure convergence.
When the limit preserves expectation, Scheffé's theorem gives `L¹` convergence and thus uniform
integrability. Conversely, integrating the conditional-expectation identity at time zero
recovers the initial expectation. -/
public theorem nonnegative_martingale_limitProcess_expectation_eq_iff_uniformIntegrable
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {X : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hX_nonneg : 0 ≤ X) :
    μ[ℱ.limitProcess X μ] = μ[X 0] ↔ UniformIntegrable X 1 μ := by
  let Xlim : Ω → ℝ := ℱ.limitProcess X μ
  constructor
  · intro h_limit_expectation
    have h_expectation_eq : ∀ n, μ[X n] = μ[X 0] := by
      intro n
      exact (martingale_expectation_eq hX (Nat.zero_le n)).symm
    let R : NNReal := Real.toNNReal (μ[X 0])
    have h_bound : ∀ n, eLpNorm (X n) 1 μ ≤ (R : ENNReal) := by
      intro n
      calc
        eLpNorm (X n) 1 μ = ENNReal.ofReal (∫ ω, ‖X n ω‖ ∂μ) := by
          rw [eLpNorm_one_eq_lintegral_enorm]
          exact (ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n)).symm
        _ = ENNReal.ofReal (μ[X n]) := by
          refine congrArg ENNReal.ofReal ?_
          refine integral_congr_ae ?_
          filter_upwards [Filter.Eventually.of_forall fun ω ↦ hX_nonneg n ω] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg hω]
        _ = ENNReal.ofReal (μ[X 0]) := by rw [h_expectation_eq n]
        _ ≤ (R : ENNReal) := le_rfl
    have h_tendsto_ae :
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Xlim ω)) :=
      hX.submartingale.ae_tendsto_limitProcess h_bound
    have h_nonneg_ae : ∀ n, 0 ≤ᵐ[μ] X n := fun n ↦ .of_forall (hX_nonneg n)
    have h_expectation_const : Tendsto (fun n ↦ μ[X n]) atTop (𝓝 (μ[X 0])) := by
      have h_eq :
          (fun n ↦ μ[X n]) = fun _ : ℕ ↦ μ[X 0] := by
        funext n
        rw [h_expectation_eq n]
      simp [h_eq]
    obtain ⟨h_limit_integrable, h_tendsto_integral_norm⟩ :=
      scheffe_of_nonnegative_ae_tendsto
        (fun n ↦ hX.integrable n) h_nonneg_ae h_tendsto_ae h_expectation_const
    have h_tendsto_integral_norm_zero :
        Tendsto (fun n ↦ ∫ ω, ‖X n ω - Xlim ω‖ ∂μ) atTop (𝓝 0) := by
      simpa [Xlim, h_limit_expectation] using h_tendsto_integral_norm
    have h_tendsto_eLpNorm :
        Tendsto (fun n ↦ eLpNorm (X n - Xlim) 1 μ) atTop (𝓝 0) := by
      have h_ofReal :
          Tendsto
            (fun n ↦ ENNReal.ofReal (∫ ω, ‖X n ω - Xlim ω‖ ∂μ))
            atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp h_tendsto_integral_norm_zero
      have h_eq :
          (fun n ↦ eLpNorm (X n - Xlim) 1 μ) =
            fun n ↦ ENNReal.ofReal (∫ ω, ‖X n ω - Xlim ω‖ ∂μ) := by
        funext n
        rw [eLpNorm_one_eq_lintegral_enorm]
        exact (ofReal_integral_norm_eq_lintegral_enorm
          ((hX.integrable n).sub h_limit_integrable)).symm
      simpa [h_eq] using h_ofReal
    refine ⟨fun n ↦ (hX.integrable n).aestronglyMeasurable, ?_, ⟨R, h_bound⟩⟩
    exact unifIntegrable_of_tendsto_Lp le_rfl (by simp)
      (fun n ↦ memLp_one_iff_integrable.mpr (hX.integrable n))
      (memLp_one_iff_integrable.mpr h_limit_integrable) h_tendsto_eLpNorm
  · intro hUI
    calc
      μ[Xlim] = ∫ ω, (μ[Xlim | ℱ 0]) ω ∂μ := by
        symm
        simpa using integral_condExp (ℱ.le 0)
      _ = μ[X 0] := by
        refine integral_congr_ae ?_
        exact (hX.ae_eq_condExp_limitProcess hUI 0).symm

/-- On a finite measure space, a pointwise nonnegative supermartingale has an integrable
signed limit `ω ↦ -(ℱ.limitProcess (-X) μ ω)` and converges to it almost everywhere. -/
public theorem Supermartingale.integrable_limitProcess_and_ae_tendsto_of_nonneg
    (hX : Supermartingale X ℱ μ) (hX_nonneg : 0 ≤ X) :
    Integrable (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (-(ℱ.limitProcess (-X) μ ω))) := by
  let R : NNReal := Real.toNNReal (μ[X 0])
  have hbound : ∀ n, eLpNorm (-X n) 1 μ ≤ R := by
    intro n
    have hexpect : μ[X n] ≤ μ[X 0] := by
      simpa only [setIntegral_univ] using
        hX.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    calc
      eLpNorm (-X n) 1 μ = ENNReal.ofReal (∫ ω, ‖-X n ω‖ ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        simpa only [Pi.neg_apply] using
          (ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n).neg).symm
      _ = ENNReal.ofReal (μ[X n]) := by
        congr 1
        apply integral_congr_ae
        exact .of_forall fun ω ↦ by
          simp only [norm_neg, Real.norm_eq_abs, abs_of_nonneg (hX_nonneg n ω)]
      _ ≤ ENNReal.ofReal (μ[X 0]) := ENNReal.ofReal_le_ofReal hexpect
      _ = (R : ENNReal) := rfl
  refine ⟨((hX.neg.memLp_limitProcess hbound).integrable le_rfl).neg, ?_⟩
  filter_upwards [hX.neg.ae_tendsto_limitProcess hbound] with ω hω
  simpa using hω.neg

/-- On a finite measure space, the canonical limit process of a uniformly integrable
submartingale is integrable. This applies to martingales via `Martingale.submartingale`. -/
public theorem Submartingale.integrable_limitProcess_of_uniformIntegrable
    (hX : Submartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Integrable (ℱ.limitProcess X μ) μ := by
  obtain ⟨R, hR⟩ := hUI.2.2
  exact (hX.memLp_limitProcess hR).integrable le_rfl

/-- On a finite measure space, the signed limit `ω ↦ -(ℱ.limitProcess (-X) μ ω)`
of a uniformly integrable supermartingale is integrable. -/
public theorem Supermartingale.integrable_limitProcess_of_uniformIntegrable
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Integrable (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) μ := by
  have h_limit :
      Integrable (ℱ.limitProcess (-X) μ) μ :=
    Submartingale.integrable_limitProcess_of_uniformIntegrable hX.neg
      (uniformIntegrable_neg hUI)
  change Integrable (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) μ
  simpa using h_limit.neg

/-- On a finite measure space, a uniformly integrable supermartingale converges almost
everywhere to `ω ↦ -(ℱ.limitProcess (-X) μ ω)`. -/
public theorem Supermartingale.ae_tendsto_limitProcess_of_uniformIntegrable
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (-(ℱ.limitProcess (-X) μ ω))) := by
  have h_neg_tendsto :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ -X n ω) atTop (𝓝 (ℱ.limitProcess (-X) μ ω)) :=
    hX.neg.ae_tendsto_limitProcess_of_uniformIntegrable (uniformIntegrable_neg hUI)
  filter_upwards [h_neg_tendsto] with ω hω
  simpa using hω.neg

/-- On a finite measure space, a uniformly integrable supermartingale converges in `L¹`
to `ω ↦ -(ℱ.limitProcess (-X) μ ω)`. -/
public theorem Supermartingale.tendsto_eLpNorm_one_limitProcess
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Tendsto (fun n ↦ eLpNorm (X n - (fun ω ↦ -(ℱ.limitProcess (-X) μ ω))) 1 μ) atTop (𝓝 0) := by
  have h_neg_tendsto :
      Tendsto (fun n ↦ eLpNorm (-X n - ℱ.limitProcess (-X) μ) 1 μ) atTop (𝓝 0) :=
    hX.neg.tendsto_eLpNorm_one_limitProcess (uniformIntegrable_neg hUI)
  have h_eq :
      (fun n ↦ eLpNorm (X n - (fun ω ↦ -(ℱ.limitProcess (-X) μ ω))) 1 μ) =
        fun n ↦ eLpNorm (-X n - ℱ.limitProcess (-X) μ) 1 μ := by
    funext n
    calc
      eLpNorm (X n - (fun ω ↦ -(ℱ.limitProcess (-X) μ ω))) 1 μ =
          eLpNorm (-(-X n - ℱ.limitProcess (-X) μ)) 1 μ := by
            refine eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
            simp [sub_eq_add_neg, add_comm]
      _ = eLpNorm (-X n - ℱ.limitProcess (-X) μ) 1 μ := by
            rw [eLpNorm_neg]
  rw [h_eq]
  exact h_neg_tendsto

-- Proof sketch: combine the `L¹` convergence of `X` to `ℱ.limitProcess X μ` with continuity of
-- conditional expectation in `L¹`, then pass to the limit in the submartingale inequalities
-- `X n ≤ 𝔼[X m | ℱ n]` for `m ≥ n`.
/-- On a finite measure space, each time slice of a uniformly integrable submartingale
is almost surely bounded above by the conditional expectation of its canonical
limit process given the filtration at that time. -/
public theorem Submartingale.ae_le_condExp_limitProcess_of_uniformIntegrable
    (hX : Submartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) (n : ℕ) :
    X n ≤ᵐ[μ] μ[ℱ.limitProcess X μ | ℱ n] := by
  let L : Ω → ℝ := ℱ.limitProcess X μ
  have hLInt : Integrable L μ := by
    -- Proof comment: the limiting process is integrable by the uniform-integrability theorem above.
    simpa [L] using Submartingale.integrable_limitProcess_of_uniformIntegrable hX hUI
  have hNegPartAesm :
      AEStronglyMeasurable (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) μ := by
    -- Proof comment: the limit gap is `ℱ n`-measurable, so its negative part is a.e. strongly
    -- measurable and we may apply `eLpNorm_eq_zero_iff` later.
    exact continuous_negPart.comp_aestronglyMeasurable
      (((stronglyMeasurable_condExp.mono (ℱ.le n)).sub
        ((hX.stronglyMeasurable n).mono (ℱ.le n))).aestronglyMeasurable)
  have hCondExpErrorTends :
      Tendsto (fun m ↦ eLpNorm (μ[X m - L | ℱ n]) 1 μ) atTop (𝓝 0) := by
    -- Proof comment: conditional expectation is an `L¹` contraction, so the conditional
    -- expectation of the error inherits the `L¹` convergence to the limit process.
    have hLimitTends :
        Tendsto (fun m ↦ eLpNorm (X m - L) 1 μ) atTop (𝓝 0) := by
      simpa [L] using hX.tendsto_eLpNorm_one_limitProcess hUI
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimitTends
      (fun _ ↦ zero_le) ?_
    intro m
    exact eLpNorm_condExp_le_eLpNorm (μ := μ) (m := ℱ n) (X m - L) le_rfl
  have hGapNonneg :
      ∀ m ≥ n, 0 ≤ᵐ[μ] μ[X m - L | ℱ n] + (μ[L | ℱ n] - X n) := by
    intro m hm
    have hRewrite :
        μ[X m - X n | ℱ n] =ᵐ[μ] μ[X m - L | ℱ n] + (μ[L | ℱ n] - X n) := by
      -- Proof comment: split the increment `X m - X n` into the error term `X m - L` and the
      -- limit gap `L - X n`, then rewrite the latter conditional expectation using adaptedness.
      calc
        μ[X m - X n | ℱ n] =ᵐ[μ] μ[(X m - L) + (L - X n) | ℱ n] := by
          exact condExp_congr_ae <| Filter.Eventually.of_forall fun ω ↦ by
            change X m ω - X n ω = (X m ω - L ω) + (L ω - X n ω)
            ring
        _ =ᵐ[μ] μ[X m - L | ℱ n] + μ[L - X n | ℱ n] := by
          exact condExp_add ((hX.integrable m).sub hLInt) (hLInt.sub (hX.integrable n)) (ℱ n)
        _ =ᵐ[μ] μ[X m - L | ℱ n] + (μ[L | ℱ n] - X n) := by
          have hGapCondExp :
              μ[L - X n | ℱ n] =ᵐ[μ] μ[L | ℱ n] - X n := by
            refine (condExp_sub hLInt (hX.integrable n) (ℱ n)).trans ?_
            exact Filter.Eventually.of_forall fun ω ↦ by
              rw [condExp_of_stronglyMeasurable (ℱ.le n) (hX.stronglyMeasurable n)
                (hX.integrable n)]
          exact EventuallyEq.rfl.add hGapCondExp
    exact (hX.condExp_sub_nonneg hm).trans hRewrite.le
  have hNegPartBound :
      ∀ m ≥ n,
        eLpNorm (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) 1 μ ≤ eLpNorm (μ[X m - L | ℱ n]) 1 μ := by
    intro m hm
    -- Proof comment: pointwise nonnegativity of the rewritten increment bounds the negative part
    -- of the limit gap by the absolute conditional-expectation error.
    refine eLpNorm_mono_ae ?_
    filter_upwards [hGapNonneg m hm] with ω hω
    have hω' :
        0 ≤ μ[X m - L | ℱ n] ω + (μ[L | ℱ n] ω - X n ω) := by
      simpa [Pi.add_apply, Pi.sub_apply] using hω
    by_cases hGap : 0 ≤ μ[L | ℱ n] ω - X n ω
    · rw [negPart_eq_zero.2 hGap]
      simp
    · have hGap' : μ[L | ℱ n] ω - X n ω < 0 := lt_of_not_ge hGap
      have hErrNonneg : 0 ≤ μ[X m - L | ℱ n] ω := by
        linarith
      rw [negPart_eq_neg.2 (le_of_lt hGap'), norm_neg, Real.norm_eq_abs, abs_of_neg hGap',
        Real.norm_eq_abs, abs_of_nonneg hErrNonneg]
      linarith
  have hNegPartNormTendsToZero :
      Tendsto (fun _ : ℕ ↦ eLpNorm (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) 1 μ) atTop (𝓝 0) := by
    -- Proof comment: the negative-part seminorm is squeezed between `0` and the vanishing
    -- conditional-expectation error seminorm.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCondExpErrorTends
      (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
    exact show
        ∀ᶠ m in atTop,
          (fun _ : ℕ ↦ eLpNorm (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) 1 μ) m ≤
            eLpNorm (μ[X m - L | ℱ n]) 1 μ from
      Filter.eventually_atTop.2 ⟨n, fun m hm ↦ hNegPartBound m hm⟩
  have hNegPartNormZero :
      eLpNorm (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) 1 μ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hNegPartNormTendsToZero
  have hNegPartZero :
      (fun ω ↦ (μ[L | ℱ n] ω - X n ω)⁻) =ᵐ[μ] 0 := by
    -- Proof comment: vanishing `eLpNorm` forces the negative part itself to vanish a.e.
    exact (eLpNorm_eq_zero_iff hNegPartAesm one_ne_zero).1 hNegPartNormZero
  -- Proof comment: zero negative part is exactly the almost-sure order relation we need.
  filter_upwards [hNegPartZero] with ω hω
  exact sub_nonneg.mp ((negPart_eq_zero).mp hω)

-- Proof sketch: apply the previous submartingale result to `-X`, identify the limiting random
-- variable of `-X` with `fun ω ↦ -ℱ.limitProcess (-X) μ ω`, and rewrite the conditional
-- expectation using `condExp_neg`.
/-- On a finite measure space, each time slice of a uniformly integrable supermartingale
is almost surely bounded below by the conditional expectation of its signed limit
`ω ↦ -(ℱ.limitProcess (-X) μ ω)` given the filtration at that time. -/
public theorem Supermartingale.ae_ge_condExp_limitProcess_of_uniformIntegrable
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) (n : ℕ) :
    μ[fun ω ↦ -ℱ.limitProcess (-X) μ ω | ℱ n] ≤ᵐ[μ] X n := by
  have h_neg_le :
      -X n ≤ᵐ[μ] μ[ℱ.limitProcess (-X) μ | ℱ n] :=
    Submartingale.ae_le_condExp_limitProcess_of_uniformIntegrable hX.neg
      (uniformIntegrable_neg hUI) n
  have h_neg_ge :
      -μ[ℱ.limitProcess (-X) μ | ℱ n] ≤ᵐ[μ] X n :=
    h_neg_le.mono fun ω hω ↦ by
      simpa using neg_le_neg hω
  exact (condExp_neg (ℱ.limitProcess (-X) μ) (ℱ n)).le.trans h_neg_ge

section

variable {Ω : Type u} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {X : ℕ → Ω → ℝ}
variable [IsFiniteMeasure μ]

/-- A real-valued martingale on a finite measure space that is uniformly integrable in `L¹`
extends to a martingale on `ℕ∞` by adjoining its canonical limit `ℱ.limitProcess X μ`
at the terminal σ-algebra `⨆ n, ℱ n`. -/
public theorem Martingale.withInfinity_limitProcess
    (hX : Martingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Martingale
      (show ℕ∞ → Ω → ℝ from ENat.recTopCoe (ℱ.limitProcess X μ) X)
      (ℱ.withInfinity) μ := by
  exact martingale_withInfinity_of_ae_eq_condExp
    hX.stronglyAdapted
    stronglyMeasurable_limitProcess
    (MeasureTheory.Submartingale.integrable_limitProcess_of_uniformIntegrable hX.submartingale hUI)
    (fun n ↦ (hX.ae_eq_condExp_limitProcess hUI n).symm)

/-- A real-valued submartingale on a finite measure space that is uniformly integrable in `L¹`
extends to a submartingale on `ℕ∞` by adjoining its canonical limit `ℱ.limitProcess X μ`
at the terminal σ-algebra `⨆ n, ℱ n`. -/
public theorem Submartingale.withInfinity_limitProcess
    (hX : Submartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Submartingale
      (show ℕ∞ → Ω → ℝ from ENat.recTopCoe (ℱ.limitProcess X μ) X)
      (ℱ.withInfinity) μ := by
  exact Submartingale.withInfinity_of_ae_le_condExp
    hX
    stronglyMeasurable_limitProcess
    (MeasureTheory.Submartingale.integrable_limitProcess_of_uniformIntegrable hX hUI)
    (MeasureTheory.Submartingale.ae_le_condExp_limitProcess_of_uniformIntegrable hX hUI)

/-- A real-valued supermartingale on a finite measure space that is uniformly integrable in `L¹`
extends to a supermartingale on `ℕ∞` by adjoining the signed limit
`ω ↦ -(ℱ.limitProcess (-X) μ ω)` at the terminal σ-algebra `⨆ n, ℱ n`. -/
public theorem Supermartingale.withInfinity_limitProcess
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Supermartingale
      (show ℕ∞ → Ω → ℝ from ENat.recTopCoe (fun ω ↦ -(ℱ.limitProcess (-X) μ ω)) X)
      (ℱ.withInfinity) μ := by
  exact Supermartingale.withInfinity_of_condExp_ae_le
    hX
    MeasureTheory.Filtration.stronglyMeasurable_neg_limitProcess
    (MeasureTheory.Supermartingale.integrable_limitProcess_of_uniformIntegrable hX hUI)
    (MeasureTheory.Supermartingale.ae_ge_condExp_limitProcess_of_uniformIntegrable hX hUI)

end

end MeasureTheory
