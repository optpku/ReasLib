/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Measure.Haar.LinearEquiv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.EssSup

/-!
# Affine changes of variables for Haar measure

The pushforward formula on restrictions controls both integrals and Lᵖ
seminorms of arbitrary representatives. A parameter space can be retained
in the product version.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Measure

variable (ν : Measure E) [IsAddHaarMeasure ν]

theorem map_add_smul_addHaar (b : E) {r : ℝ} (hr : r ≠ 0) :
    ν.map (fun x => b + r • x) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • ν := by
  change ν.map ((b + ·) ∘ (r • ·)) = _
  rw [← Measure.map_map (measurable_const_add b) (measurable_const_smul r),
    map_addHaar_smul ν hr, Measure.map_smul _ (measurable_const_add b).aemeasurable,
    map_add_left_eq_self ν b]

theorem map_add_smul_restrict_addHaar (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) :
    (ν.restrict ((fun x => b + r • x) ⁻¹' Ω)).map (fun x => b + r • x) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • ν.restrict Ω := by
  let e : E ≃ᵐ E :=
    (MeasurableEquiv.smul₀ r hr).trans (MeasurableEquiv.addLeft b)
  change (ν.restrict (e ⁻¹' Ω)).map e = _
  rw [← e.restrict_map, show ν.map e = _ from map_add_smul_addHaar ν b hr,
    Measure.restrict_smul]
  rfl

/-- The scaling factor in affine change of variables disappears on the
almost-everywhere filter. Neither the set nor the predicate needs to be measurable. -/
theorem map_ae_add_smul (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) :
    Filter.map (fun x => b + r • x) (ae (ν.restrict ((fun x => b + r • x) ⁻¹' Ω))) =
      ae (ν.restrict Ω) := by
  let e : E ≃ᵐ E := (MeasurableEquiv.smul₀ r hr).trans (MeasurableEquiv.addLeft b)
  change Filter.map e (ae (ν.restrict (e ⁻¹' Ω))) = _
  rw [e.map_ae, show (ν.restrict (e ⁻¹' Ω)).map e = _ from
    map_add_smul_restrict_addHaar ν b hr Ω, ae_ennreal_smul_measure_eq]
  exact ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hr)))

theorem ae_add_smul_iff (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) {P : E → Prop} :
    (∀ᵐ x ∂ν.restrict ((fun x => b + r • x) ⁻¹' Ω), P (b + r • x)) ↔
      ∀ᵐ y ∂ν.restrict Ω, P y := by
  rw [← ν.map_ae_add_smul b hr Ω]
  rfl

theorem essSup_comp_add_smul {A : Type*} [ConditionallyCompleteLattice A]
    (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) (f : E → A) :
    essSup (f ∘ fun x => b + r • x) (ν.restrict ((fun x => b + r • x) ⁻¹' Ω)) =
      essSup f (ν.restrict Ω) := by
  rw [essSup, Filter.limsup_comp, ν.map_ae_add_smul b hr Ω]
  rfl

theorem essInf_comp_add_smul {A : Type*} [ConditionallyCompleteLattice A]
    (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) (f : E → A) :
    essInf (f ∘ fun x => b + r • x) (ν.restrict ((fun x => b + r • x) ⁻¹' Ω)) =
      essInf f (ν.restrict Ω) :=
  ν.essSup_comp_add_smul (A := OrderDual A) b hr Ω f


theorem setIntegral_preimage_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) (f : E → F) :
    (∫ x in (fun y => b + r • y) ⁻¹' Ω, f (b + r • x) ∂ν) =
      |(r ^ Module.finrank ℝ E)⁻¹| • ∫ y in Ω, f y ∂ν := by
  let e := (MeasurableEquiv.smul₀ r hr).trans (MeasurableEquiv.addLeft b)
  have h : (ν.restrict (e ⁻¹' Ω)).map e =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • ν.restrict Ω :=
    ν.map_add_smul_restrict_addHaar b hr Ω
  change (∫ x in e ⁻¹' Ω, f (e x) ∂ν) = _
  rw [← integral_map_equiv e, h, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Exact scaling, including p = ∞. -/
theorem eLpNorm_comp_add_smul {F : Type*} [NormedAddCommGroup F] (p : ℝ≥0∞)
    (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) (f : E → F) :
    eLpNorm (fun x => f (b + r • x)) p (ν.restrict ((fun x => b + r • x) ⁻¹' Ω)) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| ^ (1 / p).toReal * eLpNorm f p (ν.restrict Ω) := by
  have he : MeasurableEmbedding (fun x => b + r • x) :=
    ((MeasurableEquiv.smul₀ r hr).trans (MeasurableEquiv.addLeft b)).measurableEmbedding
  rw [show (fun x => f (b + r • x)) = f ∘ (fun x => b + r • x) from rfl,
    ← he.eLpNorm_map_measure, map_add_smul_restrict_addHaar ν b hr,
    eLpNorm_smul_measure_of_ne_zero (by positivity)]
  rfl

theorem map_prod_add_smul_restrict_addHaar
    {T : Type*} [MeasurableSpace T] (μ : Measure T) [SFinite μ]
    (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) :
    (μ.prod (ν.restrict ((fun x => b + r • x) ⁻¹' Ω))).map
        (fun p => (p.1, b + r • p.2)) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • μ.prod (ν.restrict Ω) := by
  change (μ.prod (ν.restrict ((fun x => b + r • x) ⁻¹' Ω))).map
    (Prod.map id (fun x => b + r • x)) = _
  have hS : Measurable (fun x : E => b + r • x) :=
    (measurable_const_add b).comp (measurable_const_smul r)
  rw [← Measure.map_prod_map _ _ measurable_id hS,
    Measure.map_id, map_add_smul_restrict_addHaar ν b hr Ω, Measure.prod_smul_right]

end Measure

variable {T F : Type*} [MeasurableSpace T] [NormedAddCommGroup F]
  (μ : Measure T) [SFinite μ] (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem MemLp.comp_prod_add_smul
    {p : ℝ≥0∞} {f : T × E → F} {Ω : Set E}
    (hf : MemLp f p (μ.prod (ν.restrict Ω)))
    (b : E) {r : ℝ} (hr : r ≠ 0) :
    MemLp (fun x => f (x.1, b + r • x.2)) p
      (μ.prod (ν.restrict ((fun x => b + r • x) ⁻¹' Ω))) := by
  have hmap : MemLp f p
      ((μ.prod (ν.restrict ((fun x => b + r • x) ⁻¹' Ω))).map
        (fun x => (x.1, b + r • x.2))) := by
    rw [Measure.map_prod_add_smul_restrict_addHaar ν μ b hr Ω]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map
    ((measurable_fst.prodMk ((measurable_const_add b).comp
      ((measurable_const_smul r).comp measurable_snd))).aemeasurable)

theorem exists_lp_comp_prod_add_smul
    {p : ℝ≥0∞} {Ω : Set E} (f : Lp F p (μ.prod (ν.restrict Ω)))
    (b : E) {r : ℝ} (hr : r ≠ 0) :
    ∃ u : Lp F p (μ.prod (ν.restrict ((fun x => b + r • x) ⁻¹' Ω))),
      u =ᵐ[μ.prod (ν.restrict ((fun x => b + r • x) ⁻¹' Ω))]
        fun x => f (x.1, b + r • x.2) := by
  let h := (Lp.memLp f).comp_prod_add_smul μ ν b hr
  exact ⟨h.toLp _, h.coeFn_toLp⟩

theorem quasiMeasurePreserving_prod_add_smul_restrict
    (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) :
    QuasiMeasurePreserving (fun x : T × E => (x.1, b + r • x.2))
      (μ.prod (ν.restrict ((fun x => b + r • x) ⁻¹' Ω)))
      (μ.prod (ν.restrict Ω)) := by
  refine ⟨measurable_fst.prodMk ((measurable_const_add b).comp
    ((measurable_const_smul r).comp measurable_snd)), ?_⟩
  rw [Measure.map_prod_add_smul_restrict_addHaar ν μ b hr Ω]
  exact Measure.smul_absolutelyContinuous


theorem integral_prod_comp_add_smul [NormedSpace ℝ F]
    (f : T × E → F) (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) :
    (∫ x, f (x.1, b + r • x.2)
      ∂μ.prod (ν.restrict ((fun y => b + r • y) ⁻¹' Ω))) =
      |(r ^ Module.finrank ℝ E)⁻¹| • ∫ x, f x ∂μ.prod (ν.restrict Ω) := by
  let e : T × E ≃ᵐ T × E := (MeasurableEquiv.refl T).prodCongr
    ((MeasurableEquiv.smul₀ r hr).trans (MeasurableEquiv.addLeft b))
  have hmap :
      (μ.prod (ν.restrict ((fun y => b + r • y) ⁻¹' Ω))).map e =
        ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • μ.prod (ν.restrict Ω) :=
    Measure.map_prod_add_smul_restrict_addHaar ν μ b hr Ω
  change (∫ x, f (e x)
    ∂μ.prod (ν.restrict ((fun y => b + r • y) ⁻¹' Ω))) = _
  rw [← integral_map_equiv e, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem integral_prod_abs_pow_smul_comp_add_smul [NormedSpace ℝ F]
    (f : T × E → F) (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) :
    (∫ x, |r ^ Module.finrank ℝ E| • f (x.1, b + r • x.2)
      ∂μ.prod (ν.restrict ((fun y => b + r • y) ⁻¹' Ω))) =
      ∫ x, f x ∂μ.prod (ν.restrict Ω) := by
  rw [integral_smul, integral_prod_comp_add_smul μ ν f b hr Ω, smul_smul,
    abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr (pow_ne_zero _ hr)), one_smul]

theorem MemLp.comp_add_smul
    {ν : Measure E} [Measure.IsAddHaarMeasure ν]
    {p : ℝ≥0∞} {f : E → F} {Ω : Set E}
    (hf : MemLp f p (ν.restrict Ω)) (b : E) {r : ℝ} (hr : r ≠ 0) :
    MemLp (fun x => f (b + r • x)) p
      (ν.restrict ((fun x => b + r • x) ⁻¹' Ω)) := by
  have hmap : MemLp f p
      ((ν.restrict ((fun x => b + r • x) ⁻¹' Ω)).map (fun x => b + r • x)) := by
    rw [Measure.map_add_smul_restrict_addHaar ν b hr Ω]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map
    (((measurable_const_add b).comp (measurable_const_smul r)).aemeasurable)

theorem quasiMeasurePreserving_add_smul_restrict
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    (b : E) {r : ℝ} (hr : r ≠ 0) (Ω : Set E) :
    QuasiMeasurePreserving (fun x : E => b + r • x)
      (ν.restrict ((fun x => b + r • x) ⁻¹' Ω)) (ν.restrict Ω) := by
  refine ⟨(measurable_const_add b).comp (measurable_const_smul r), ?_⟩
  rw [Measure.map_add_smul_restrict_addHaar ν b hr Ω]
  exact Measure.smul_absolutelyContinuous


end MeasureTheory

end

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace ContinuousAffineEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

instance isAddHaarMeasure_map (e : E ≃ᴬ[𝕜] F) (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    Measure.IsAddHaarMeasure (μ.map e) := by
  let L : E ≃L[𝕜] F :=
    { toLinearEquiv := e.toAffineEquiv.linear
      continuous_toFun := e.toContinuousAffineMap.contLinear.continuous
      continuous_invFun := e.symm.toContinuousAffineMap.contLinear.continuous }
  have he : (e : E → F) = (fun y => y + e 0) ∘ L := by
    funext x
    exact congrFun e.toAffineEquiv.toAffineMap.decomp x
  have hc : Measurable (fun y : F => y + e 0) := (continuous_id.add continuous_const).measurable
  rw [he, ← Measure.map_map hc L.continuous.measurable]
  infer_instance

end ContinuousAffineEquiv

namespace MeasureTheory

theorem MemLp.comp_affineEquiv
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [ContinuousENorm G]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᴬ[ℝ] F) {μ : Measure E} {ν : Measure F}
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    {Ω : Set F} {p : ℝ≥0∞} {f : F → G} (hf : MemLp f p (ν.restrict Ω)) :
    MemLp (f ∘ e) p (μ.restrict (e ⁻¹' Ω)) := by
  let : FiniteDimensional ℝ F := e.toAffineEquiv.linear.finiteDimensional
  have hm : MeasurePreserving e μ (μ.map e) := ⟨e.continuous.measurable, rfl⟩
  apply MemLp.comp_measurePreserving (ν := (μ.map e).restrict Ω) _
    (hm.restrict_preimage_emb e.toHomeomorph.isClosedEmbedding.measurableEmbedding Ω)
  rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) ν, Measure.restrict_smul]
  exact hf.smul_measure ENNReal.coe_ne_top

theorem LocallyIntegrableOn.comp_affineEquiv
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [ContinuousENorm G]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᴬ[ℝ] F) {μ : Measure E} {ν : Measure F}
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    {Ω : Set F} {f : F → G} (hf : LocallyIntegrableOn f Ω ν) :
    LocallyIntegrableOn (f ∘ e) (e ⁻¹' Ω) μ := by
  intro x hx
  obtain ⟨W, hW, hfW⟩ := hf (e x) hx
  refine ⟨e ⁻¹' W, ?_, ?_⟩
  · exact (e.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun y (hy : y ∈ e ⁻¹' Ω) => hy)) hW
  · exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hfW).comp_affineEquiv e)


end MeasureTheory
namespace MeasureTheory.Measure

theorem setIntegral_preimage_affineEquiv
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᴬ[ℝ] F) (μ : Measure E) (ν : Measure F)
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν] (Ω : Set F) (f : F → G) :
    (∫ x in e ⁻¹' Ω, f (e x) ∂μ) =
      Measure.addHaarScalarFactor (μ.map e) ν • ∫ y in Ω, f y ∂ν := by
  let : FiniteDimensional ℝ F := e.toAffineEquiv.linear.finiteDimensional
  have hm : MeasurePreserving e μ (μ.map e) := ⟨e.continuous.measurable, rfl⟩
  have ht := hm.restrict_preimage_emb e.toHomeomorph.isClosedEmbedding.measurableEmbedding Ω
  rw [ht.integral_comp e.toHomeomorph.isClosedEmbedding.measurableEmbedding f]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) ν]
  rw [Measure.restrict_smul, integral_smul_nnreal_measure]

end MeasureTheory.Measure

end

/-- Exact preimage of a ball under dilation and translation. -/
theorem Metric.preimage_ball_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (fun x => b + r • x) ⁻¹' Metric.ball b R = Metric.ball (0 : E) (R / r) := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
    norm_smul, Real.norm_of_nonneg hr.le, lt_div_iff₀ hr, mul_comm r]

theorem Metric.preimage_ball_inv_smul_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (fun x => r⁻¹ • (x - b)) ⁻¹' Metric.ball (0 : E) R = Metric.ball b (r * R) := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]

namespace MeasureTheory

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Integrability is preserved and reflected by every invertible homothety. -/
theorem integrableOn_comp_add_smul_iff (b : E) {r : ℝ} (hr : r ≠ 0)
    (Ω : Set E) (f : E → F) :
    IntegrableOn (fun x => f (b + r • x)) ((fun x => b + r • x) ⁻¹' Ω) μ ↔
      IntegrableOn f Ω μ := by
  have he : MeasurableEmbedding (fun x => b + r • x) :=
    ((MeasurableEquiv.smul₀ r hr).trans (MeasurableEquiv.addLeft b)).measurableEmbedding
  rw [IntegrableOn, show (fun x => f (b + r • x)) = f ∘ (fun x => b + r • x) from rfl,
    ← he.integrable_map_iff, Measure.map_add_smul_restrict_addHaar μ b hr]
  exact integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top

theorem integrableOn_comp_ball_add_smul_iff (b : E) {r : ℝ} (hr : 0 < r)
    (R : ℝ) (f : E → F) :
    IntegrableOn (fun x => f (b + r • x)) (ball (0 : E) R) μ ↔
      IntegrableOn f (ball b (r * R)) μ := by
  simpa only [preimage_ball_add_smul _ hr, mul_div_cancel_left₀ _ hr.ne'] using
    integrableOn_comp_add_smul_iff μ b hr.ne' (ball b (r * R)) f

theorem Measure.map_add_smul_restrict_ball (b : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (μ.restrict (ball (0 : E) R)).map (fun x => b + r • x) =
      ENNReal.ofReal (|r ^ Module.finrank ℝ E|⁻¹) • μ.restrict (ball b (r * R)) := by
  simpa only [preimage_ball_add_smul _ hr, mul_div_cancel_left₀ _ hr.ne', abs_inv] using
    μ.map_add_smul_restrict_addHaar b hr.ne' (ball b (r * R))

theorem Measure.map_inv_smul_sub_restrict_ball (b : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (μ.restrict (ball b (r * R))).map (fun x => r⁻¹ • (x - b)) =
      ENNReal.ofReal (|r⁻¹ ^ Module.finrank ℝ E|⁻¹) • μ.restrict (ball (0 : E) R) := by
  have he : (fun x => -(r⁻¹ • b) + r⁻¹ • x) = fun x => r⁻¹ • (x - b) := by
    ext x
    rw [smul_sub, sub_eq_neg_add]
  simpa only [he, preimage_ball_inv_smul_sub _ hr, abs_inv] using
    μ.map_add_smul_restrict_addHaar (-(r⁻¹ • b)) (inv_ne_zero hr.ne') (ball (0 : E) R)

end MeasureTheory
