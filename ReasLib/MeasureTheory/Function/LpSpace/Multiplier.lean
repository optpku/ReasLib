/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Function.Holder
public import ReasLib.MeasureTheory.Function.LpSeminorm.Restriction
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Essentially bounded multipliers on Lᵖ -/

@[expose] public section

open scoped ENNReal
open Filter

namespace MeasureTheory.Lp

variable {X 𝕜 E : Type*} [MeasurableSpace X] {μ : Measure X} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Pointwise multiplication by an L∞ scalar function as a bounded operator. -/
noncomputable def smulL (c : Lp 𝕜 ∞ μ) : Lp E p μ →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun := fun f => c • f
      map_add' := fun f g => Lp.add_smul c f g
      map_smul' := fun r f => (Lp.smul_comm r c f).symm }
    ‖c‖ (fun f => Lp.norm_smul_le c f)

theorem coeFn_smulL (c : Lp 𝕜 ∞ μ) (f : Lp E p μ) :
    smulL c f =ᵐ[μ] fun x => c x • f x :=
  Lp.coeFn_lpSMul c f

theorem norm_smulL_le (c : Lp 𝕜 ∞ μ) : ‖smulL (p := p) (E := E) c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => Lp.norm_smul_le c f

/-- The same operator specified by a representative and its essential bound. -/
noncomputable def smulOfBound {c : X → 𝕜} {C : ℝ} (hc : AEStronglyMeasurable c μ)
    (hb : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) : Lp E p μ →L[𝕜] Lp E p μ :=
  smulL ((memLp_top_of_bound hc C hb).toLp c)

theorem coeFn_smulOfBound {c : X → 𝕜} {C : ℝ} (hc : AEStronglyMeasurable c μ)
    (hb : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) (f : Lp E p μ) :
    smulOfBound hc hb f =ᵐ[μ] fun x => c x • f x := by
  refine (coeFn_smulL ((memLp_top_of_bound hc C hb).toLp c) f).trans ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_top_of_bound hc C hb)] with x hx
  rw [hx]

theorem norm_smulOfBound_le {c : X → 𝕜} {C : ℝ} (hc : AEStronglyMeasurable c μ)
    (hb : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) (hC : 0 ≤ C) :
    ‖smulOfBound (p := p) (E := E) hc hb‖ ≤ C := by
  unfold smulOfBound
  refine (norm_smulL_le ((memLp_top_of_bound hc C hb).toLp c)).trans ?_
  rw [Lp.norm_toLp, eLpNorm_exponent_top hc]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hb)).trans_eq (ENNReal.toReal_ofReal hC)

end MeasureTheory.Lp

open MeasureTheory
/-- A continuous coefficient gives one bound for multiplication on every Lᵖ
over a compact set, with no measurability hypothesis on the second factor. -/
theorem IsCompact.exists_eLpNorm_smul_le {X 𝕜 E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {K : Set X} (hK : IsCompact K) (hm : MeasurableSet K) {a : X → 𝕜}
    (ha : ContinuousOn a K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure X) (p : ℝ≥0∞) (u : X → E),
      eLpNorm (fun x => a x • u x) p (μ.restrict K) ≤
        ENNReal.ofReal C * eLpNorm u p (μ.restrict K) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ha
  have hC : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 B, hC, fun μ p u => ?_⟩
  by_cases hu : AEStronglyMeasurable u (μ.restrict K)
  · have ham : AEStronglyMeasurable a (μ.restrict K) := by
      borelize 𝕜
      exact aestronglyMeasurable_iff_aemeasurable_separable.2
        ⟨ha.aemeasurable hm, a '' K, (hK.image_of_continuousOn ha).isSeparable,
          mem_of_superset (self_mem_ae_restrict hm) (Set.subset_preimage_image _ _)⟩
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ham.smul hu) ?_ p
    filter_upwards [ae_restrict_mem hm] with x hx
    change ‖a x • u x‖ ≤ max 1 B * ‖u x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_right _ _)) (norm_nonneg _)
  · rw [eLpNorm_of_not_aestronglyMeasurable hu, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top

/-- The same multiplier bound for functions supported on a fixed compact set,
uniform in the exponent and the measure. -/
theorem IsCompact.exists_eLpNorm_smul_le_of_ae_zero_off {X 𝕜 E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {K : Set X} (hK : IsCompact K) (hm : MeasurableSet K) {a : X → 𝕜}
    (ha : ContinuousOn a K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure X) (p : ℝ≥0∞) (u : X → E),
      (∀ᵐ x ∂μ, x ∉ K → u x = 0) →
      eLpNorm (fun x => a x • u x) p μ ≤ ENNReal.ofReal C * eLpNorm u p μ := by
  obtain ⟨C, hC, h⟩ := hK.exists_eLpNorm_smul_le (E := E) hm ha
  refine ⟨C, hC, fun μ p u hu => ?_⟩
  have hz : ∀ᵐ x ∂μ, x ∉ K → a x • u x = 0 :=
    hu.mono fun x hx h => by rw [hx h, smul_zero]
  rw [eLpNorm_eq_restrict_of_ae_zero_off hm.nullMeasurableSet hu,
    eLpNorm_eq_restrict_of_ae_zero_off (f := fun x => a x • u x) hm.nullMeasurableSet hz]
  exact h μ p u
