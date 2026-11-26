module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

public section

open scoped MeasureTheory

namespace MeasureTheory

universe u v

section Elementary

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- For integrable real functions `X` and `Y`, conditional expectation commutes almost everywhere
with the affine combination `c • X + Y`. -/
theorem condExp_smul_add {ℱ : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (c : ℝ) (hX : Integrable X P) (hY : Integrable Y P) :
    P[c • X + Y | ℱ] =ᵐ[P] c • P[X | ℱ] + P[Y | ℱ] := by
  calc
    P[c • X + Y | ℱ] =ᵐ[P] P[c • X | ℱ] + P[Y | ℱ] := condExp_add (hX.smul c) hY ℱ
    _ =ᵐ[P] c • P[X | ℱ] + P[Y | ℱ] := (condExp_smul c X ℱ).add Filter.EventuallyEq.rfl

/-- If `X` and `X * Y` are integrable and `Y` is measurable with respect to `ℱ`, then
conditioning `X * Y` on `ℱ` gives the product of the conditional expectation of `X` and `Y`
almost everywhere. -/
theorem condExp_mul_of_measurable_right {ℱ : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hX : Integrable X P) (hXY : Integrable (X * Y) P)
    (hY_meas : Measurable[ℱ] Y) :
    P[X * Y | ℱ] =ᵐ[P] P[X | ℱ] * Y :=
  condExp_mul_of_stronglyMeasurable_right hY_meas.stronglyMeasurable hXY hX

/-- An integrable real function measurable with respect to a sub-σ-algebra `ℱ` agrees almost
everywhere with its conditional expectation, provided the trimmed measure is σ-finite. -/
theorem condExp_of_measurable_ae_eq {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {Y : Ω → ℝ}
    [SigmaFinite (P.trim hℱ)] (hY : Integrable Y P) (hY_meas : Measurable[ℱ] Y) :
    P[Y | ℱ] =ᵐ[P] Y :=
  Filter.EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hℱ hY_meas.stronglyMeasurable hY

/-- An integrable ambient-measurable real function agrees almost everywhere with its conditional
expectation on its generated σ-algebra, provided the trimmed measure is σ-finite. -/
theorem condExp_comap_self_ae_eq {Y : Ω → ℝ} (hY : Integrable Y P) (hY_meas : Measurable[mΩ] Y)
    [SigmaFinite (P.trim hY_meas.comap_le)] :
    P[Y | MeasurableSpace.comap Y (borel ℝ)] =ᵐ[P] Y :=
  Filter.EventuallyEq.of_eq <|
    condExp_of_stronglyMeasurable hY_meas.comap_le (comap_measurable Y).stronglyMeasurable hY

/-- If `𝒢 ≤ ℱ` and the measure trimmed to the ambient sub-σ-algebra `ℱ` is σ-finite,
conditioning the `𝒢`-conditional expectation of a real function on `ℱ` leaves it unchanged
almost everywhere. -/
theorem condExp_tower_right_ae_eq {ℱ 𝒢 : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) (h𝒢ℱ : 𝒢 ≤ ℱ)
    [SigmaFinite (P.trim hℱ)] {X : Ω → ℝ} :
    P[P[X | 𝒢] | ℱ] =ᵐ[P] P[X | 𝒢] := by
  refine Filter.EventuallyEq.of_eq ?_
  exact condExp_of_stronglyMeasurable hℱ (stronglyMeasurable_condExp.mono h𝒢ℱ)
    integrable_condExp

end Elementary

section L2

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]

/-- Under a probability measure `P`, the conditional expectation of a square-integrable real
function `X` onto a sub-σ-algebra `ℱ` minimizes the extended L² error among square-integrable
real functions measurable with respect to `ℱ`. -/
theorem eLpNorm_sub_condExp_le {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hY_meas : Measurable[ℱ] Y) :
    eLpNorm (X - P[X | ℱ]) 2 P ≤ eLpNorm (X - Y) 2 P := by
  let X₂ := hX.toLp X
  let Y₂ := hY.toLp Y
  let U := @lpMeas Ω ℝ ℝ _ _ _ ℱ mΩ 2 P
  -- The L² conditional expectation is the orthogonal projection onto the measurable classes.
  let C : U := condExpL2 ℝ ℝ hℱ X₂
  have hY_mem : Y₂ ∈ U :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨Y, hY_meas.stronglyMeasurable, hY.coeFn_toLp⟩
  have hmin : ‖X₂ - (C : Lp ℝ 2 P)‖ = ⨅ Z : U, ‖X₂ - Z‖ := by
    apply (U.norm_eq_iInf_iff_inner_eq_zero C.property).2
    intro Z hZ
    have hZ_meas : AEStronglyMeasurable[ℱ] (Z : Ω → ℝ) P :=
      mem_lpMeas_iff_aestronglyMeasurable.mp hZ
    change inner ℝ (X₂ - (C : Lp ℝ 2 P)) Z = 0
    rw [inner_sub_left, show inner ℝ (C : Lp ℝ 2 P) Z = inner ℝ X₂ Z from
      inner_condExpL2_eq_inner_fun hℱ X₂ Z hZ_meas, sub_self]
  have hproj : ‖X₂ - (C : Lp ℝ 2 P)‖ ≤ ‖X₂ - Y₂‖ := by
    rw [hmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨Y₂, hY_mem⟩ : U)
  have hdist : edist X₂ (C : Lp ℝ 2 P) ≤ edist X₂ Y₂ := by
    simpa only [Lp.edist_dist, dist_eq_norm] using ENNReal.ofReal_le_ofReal hproj
  -- Transport the distance bound from L² classes to the original functions.
  have hC : ((C : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] P[X | ℱ] :=
    hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) hℱ
  rw [Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae (hX.coeFn_toLp.sub hC),
    eLpNorm_congr_ae (hX.coeFn_toLp.sub hY.coeFn_toLp)] at hdist
  exact hdist

end L2

section Lp

open Filter
open scoped ENNReal Topology

/-- On a finite-measure space, if a sequence of real-valued `Lᵖ` functions converges in the
extended `Lᵖ` seminorm to `X ∈ Lᵖ` for `p ≥ 1`, then their conditional expectations with
respect to a fixed sub-σ-algebra converge in the same seminorm to the conditional expectation
of `X`. -/
theorem tendsto_eLpNorm_condExp_sub_of_tendsto_eLpNorm {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) {X : Ω → ℝ} {XSeq : ℕ → Ω → ℝ}
    (hX : MemLp X p μ) (hXSeq : ∀ n, MemLp (XSeq n) p μ)
    (h_tendsto : Tendsto (fun n ↦ eLpNorm (XSeq n - X) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (μ[XSeq n | ℱ] - μ[X | ℱ]) p μ) atTop (𝓝 0) := by
  have hp_one : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hX_int : Integrable X μ :=
    memLp_one_iff_integrable.1 <| hX.mono_exponent hp_one
  have hterm_bound :
      ∀ n, eLpNorm (μ[XSeq n | ℱ] - μ[X | ℱ]) p μ ≤ eLpNorm (XSeq n - X) p μ := by
    intro n
    have hXSeq_int : Integrable (XSeq n) μ :=
      memLp_one_iff_integrable.1 <| (hXSeq n).mono_exponent hp_one
    -- Apply contraction after moving the difference inside the conditional expectation.
    calc
      eLpNorm (μ[XSeq n | ℱ] - μ[X | ℱ]) p μ = eLpNorm (μ[XSeq n - X | ℱ]) p μ :=
        eLpNorm_congr_ae (condExp_sub hXSeq_int hX_int ℱ).symm
      _ ≤ eLpNorm (XSeq n - X) p μ := eLpNorm_condExp_le_eLpNorm (XSeq n - X) hp_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto
    (fun _ ↦ zero_le) hterm_bound

end Lp

variable {Ω : Type u} [MeasurableSpace Ω]
variable {S : Type v} [mS : MeasurableSpace S]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : Ω → ℝ} {Y : Ω → S}

/-- For a probability measure `P`, an integrable real-valued function `X`, and a measurable
map `Y`, the conditional expectation of `X` given `Y` is taken with respect to `mS.comap Y`.
Its integral over any set measurable in that pullback σ-algebra equals the integral of `X`
over the same set. -/
theorem setIntegral_condExp_comap
    (hX : Integrable X P) (hY : Measurable Y) {s : Set Ω}
    (hs : MeasurableSet[mS.comap Y] s) :
    ∫ ω in s, P[X | mS.comap Y] ω ∂P = ∫ ω in s, X ω ∂P :=
  MeasureTheory.setIntegral_condExp hY.comap_le hX hs

end MeasureTheory
