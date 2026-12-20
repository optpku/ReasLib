/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.MeasureTheory.Measure.SeparatingFamily
public import ReasLib.MeasureTheory.Measure.Tight
public import ReasLib.MeasureTheory.VectorMeasure.TotalVariation
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import ReasLib.Topology.Compactification.OnePoint
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weak topology on finite and probability measures

Setwise convergence and convergence in total variation each imply weak
convergence of finite measures. The weak topology on finite measures is
metrizable over a separable metric Borel space. Over a locally compact
Polish metric Borel space, both the finite and probability measure spaces
are Polish in their weak topologies.

For measures of mass at most one on a Polish metric Borel space, Prokhorov's
criterion identifies tightness with relative weak sequential compactness.
On a compact metric base the subprobability measures are weakly sequentially
compact. Tightness also gives a convergence criterion using integrals against
a separating family of bounded continuous real functions.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 13.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction ENNReal Topology

universe u v

namespace MeasureTheory

namespace FiniteMeasure

/-- A sequence of finite measures that converges on every measurable set converges weakly
against bounded continuous real-valued tests. -/
theorem tendsto_of_setwise_tendsto
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → FiniteMeasure E} {μ : FiniteMeasure E}
    (h :
      ∀ A : Set E, MeasurableSet A →
        Tendsto (fun n ↦ (μs n : Measure E) A) atTop (𝓝 ((μ : Measure E) A))) :
    Tendsto μs atTop (𝓝 μ) := by
  by_cases hμ : μ = 0
  · -- Proof comment: if the limit mass is zero, setwise convergence on `univ` already forces the
    -- total masses to vanish, so the finite measures converge weakly to `0`.
    have hmass :
        Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 0) := by
      have hmassEN : Tendsto (fun n ↦ (μs n : Measure E) Set.univ) atTop (𝓝 0) := by
        simpa [hμ] using h Set.univ MeasurableSet.univ
      exact (ENNReal.tendsto_toNNReal (measure_ne_top (0 : Measure E) Set.univ)).comp hmassEN
    simpa [hμ] using FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass
  have hE : Nonempty E := by
    by_contra hE
    have hEmpty : IsEmpty E := not_nonempty_iff.mp hE
    have hzero : μ = 0 := by
      apply Subtype.ext
      ext s hs
      have hsEmpty : s = ∅ := by
        ext x
        exact (hEmpty.false x).elim
      simp [hsEmpty]
    exact hμ hzero
  -- Local instance justification (proof-local temporary data): normalization is defined on a nonempty base, which follows here from the nonzero limit.
  letI : Nonempty E := hE
  have hmass :
      Tendsto (fun n ↦ (μs n).mass) atTop (𝓝 μ.mass) := by
    have hmassEN :
        Tendsto (fun n ↦ (μs n : Measure E) Set.univ) atTop
          (𝓝 ((μ : Measure E) Set.univ)) :=
      h Set.univ MeasurableSet.univ
    change Tendsto (fun n ↦ ENNReal.toNNReal ((μs n : Measure E) Set.univ)) atTop
      (𝓝 (ENNReal.toNNReal ((μ : Measure E) Set.univ)))
    exact (ENNReal.tendsto_toNNReal (measure_ne_top (μ : Measure E) Set.univ)).comp hmassEN
  have hEventuallyNonzero : ∀ᶠ n in atTop, μs n ≠ 0 := by
    -- Proof comment: nonzero limit mass makes the approximating masses eventually nonzero.
    have hNonzeroNhds : {0}ᶜ ∈ 𝓝 μ.mass :=
      isOpen_compl_singleton.mem_nhds ((FiniteMeasure.mass_nonzero_iff μ).2 hμ)
    filter_upwards [hmass hNonzeroNhds] with n hn
    exact (FiniteMeasure.mass_nonzero_iff (μs n)).mp hn
  have hnormalizeOpens :
      ∀ G : Set E, IsOpen G →
        μ.normalize G ≤ atTop.liminf (fun n ↦ (μs n).normalize G) := by
    intro G hG
    have hGm : MeasurableSet G := hG.measurableSet
    have hGmass :
        Tendsto (fun n ↦ (μs n) G) atTop (𝓝 (μ G)) := by
      have hGEN :
          Tendsto (fun n ↦ (μs n : Measure E) G) atTop (𝓝 ((μ : Measure E) G)) :=
        h G hGm
      change Tendsto (fun n ↦ ENNReal.toNNReal ((μs n : Measure E) G)) atTop
        (𝓝 (ENNReal.toNNReal ((μ : Measure E) G)))
      exact (ENNReal.tendsto_toNNReal (measure_ne_top (μ : Measure E) G)).comp hGEN
    have hMassInv :
        Tendsto (fun n ↦ ((μs n).mass)⁻¹) atTop (𝓝 (μ.mass⁻¹)) := by
      exact (continuousAt_inv₀ ((FiniteMeasure.mass_nonzero_iff μ).2 hμ)).tendsto.comp hmass
    have hRewrite :
        ∀ᶠ n in atTop, (μs n).normalize G = ((μs n).mass)⁻¹ * (μs n) G := by
      filter_upwards [hEventuallyNonzero] with n hn
      exact (μs n).normalize_eq_of_nonzero hn G
    have hNormalize :
        Tendsto (fun n ↦ (μs n).normalize G) atTop (𝓝 (μ.normalize G)) := by
      refine (tendsto_congr' hRewrite).2 ?_
      have hMul := hMassInv.mul hGmass
      exact (μ.normalize_eq_of_nonzero hμ G).symm ▸ hMul
    rw [hNormalize.liminf_eq]
  have hnormalize :
      Tendsto (fun n ↦ (μs n).normalize) atTop (𝓝 μ.normalize) :=
    MeasureTheory.tendsto_of_forall_isOpen_le_liminf hnormalizeOpens
  -- Proof comment: weak convergence of the normalized probabilities together with convergence of
  -- the masses reconstructs weak convergence of the finite measures themselves.
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
    hnormalize hmass

/-- A sequence of finite measures on a metric Borel space converges weakly to a
finite measure if the total variation norms of the signed differences tend to zero. -/
-- The norm bounds each measurable-set mass difference, giving setwise convergence.
theorem tendsto_of_totalVariationNorm_tendsto_zero
    {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E)
    (h_tv : Tendsto
      (fun n ↦
        SignedMeasure.totalVariationNorm E
          ((μs n : Measure E).toSignedMeasure - (μ : Measure E).toSignedMeasure))
      atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_setwise_tendsto
  intro A hA
  have hA_dist :
      Tendsto (fun n ↦ dist ((μs n) A) (μ A)) atTop (𝓝 0) := by
    have hA_le :
        ∀ n,
          dist ((μs n) A) (μ A) ≤
            SignedMeasure.totalVariationNorm E
              ((μs n : Measure E).toSignedMeasure - (μ : Measure E).toSignedMeasure) := by
      intro n
      simpa [NNReal.dist_eq, FiniteMeasure.measureReal_eq_coe_coeFn,
        Measure.toSignedMeasure_sub_apply hA] using
        SignedMeasure.abs_apply_le_totalVariationNorm hA
          ((μs n : Measure E).toSignedMeasure - (μ : Measure E).toSignedMeasure)
    exact squeeze_zero (fun n ↦ dist_nonneg) hA_le h_tv
  have hA' :
      Tendsto (fun n ↦ ENNReal.ofNNReal ((μs n) A)) atTop
        (𝓝 (ENNReal.ofNNReal (μ A))) :=
    (ENNReal.continuous_coe.tendsto (μ A)).comp (tendsto_iff_dist_tendsto_zero.2 hA_dist)
  simpa [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hA'

end FiniteMeasure

/-- The weak topology on probability measures over a compact Polish Borel space is Polish. -/
private theorem probabilityMeasure_polish_of_compact
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [PolishSpace X] :
    PolishSpace (MeasureTheory.ProbabilityMeasure X) := by
  -- Local instance justification (defeq pin): the compatible metric on the compact probability space supplies a uniformity for completeness while preserving its weak topology.
  letI : MetricSpace (MeasureTheory.ProbabilityMeasure X) :=
    TopologicalSpace.metrizableSpaceMetric _
  -- Proof comment: on a compact base space, Prokhorov compactness plus metrizability upgrades the
  -- probability-measure weak topology to a Polish space.
  infer_instance

section Cemetery

variable {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

-- The cemetery model uses the Borel σ-algebra of the sum topology throughout. The
-- measurable sum structure alone does not supply BorelSpace for this carrier.
-- Local instance justification (defeq pin): the private cemetery maps share the Borel measurable carrier of the disjoint sum.
local instance : MeasurableSpace (E ⊕ Unit) := borel (E ⊕ Unit)
-- Local instance justification (defeq pin): the Borel equality certifies the sum σ-algebra fixed for the cemetery maps.
local instance : BorelSpace (E ⊕ Unit) := ⟨rfl⟩

/-- Restrict a bounded continuous test function on `E ⊕ Unit` to the
`Sum.inl` copy of `E`. -/
private def inlRestrictedTest (g : (E ⊕ Unit) →ᵇ ℝ) : E →ᵇ ℝ :=
  { toContinuousMap := g.toContinuousMap.comp ⟨Sum.inl, continuous_inl⟩
    map_bounded' := by
      rcases g.map_bounded' with ⟨C, hC⟩
      exact ⟨C, fun x y ↦ hC (Sum.inl x) (Sum.inl y)⟩ }

/-- Extend a bounded continuous test function on `E` to `E ⊕ Unit` by
setting the cemetery-point value to `0`. -/
private def cemeteryExtendedTest (f : E →ᵇ ℝ) : (E ⊕ Unit) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨Sum.elim f (fun _ : Unit ↦ 0), Continuous.sumElim f.continuous continuous_const⟩
    (2 * ‖f‖)
    (by
      intro x y
      rcases x with x | x <;> rcases y with y | y
      · simpa using f.dist_le_two_norm x y
      · have hxy : dist (f x) 0 ≤ 2 * ‖f‖ := by
          calc
            dist (f x) 0 = ‖f x‖ := by simp
            _ ≤ ‖f‖ := f.norm_coe_le_norm x
            _ ≤ 2 * ‖f‖ := by nlinarith [norm_nonneg f]
        simpa using hxy
      · have hyx : dist 0 (f y) ≤ 2 * ‖f‖ := by
          calc
            dist 0 (f y) = ‖f y‖ := by simp
            _ ≤ ‖f‖ := f.norm_coe_le_norm y
            _ ≤ 2 * ‖f‖ := by nlinarith [norm_nonneg f]
        simpa using hyx
      · simp)

/-- The cemetery extension agrees with the original test function on the
`Sum.inl` copy of `E`. -/
@[simp] private theorem cemeteryExtendedTest_inl (f : E →ᵇ ℝ) (x : E) :
    cemeteryExtendedTest f (Sum.inl x) = f x :=
  by simp [cemeteryExtendedTest]

/-- The cemetery extension vanishes at the added cemetery point. -/
@[simp] private theorem cemeteryExtendedTest_inr (f : E →ᵇ ℝ) (u : Unit) :
    cemeteryExtendedTest f (Sum.inr u) = 0 :=
  by simp [cemeteryExtendedTest]

/-- Restricting the cemetery extension back to `E` recovers the original
test function. -/
@[simp] private theorem inlRestrictedTest_cemeteryExtendedTest (f : E →ᵇ ℝ) :
    inlRestrictedTest (cemeteryExtendedTest f) = f := by
  ext x
  change cemeteryExtendedTest f (Sum.inl x) = f x
  simp

/-- Encode a finite measure as a probability measure on `E ⊕ Unit` by
adding a cemetery atom and renormalizing by the total mass plus one. -/
private def finiteMeasureCemeteryMeasure (μ : MeasureTheory.FiniteMeasure E) :
    Measure (E ⊕ Unit) :=
  ((ENNReal.ofNNReal (μ.mass + 1))⁻¹ • Measure.map Sum.inl (μ : Measure E)) +
    ((ENNReal.ofNNReal (μ.mass + 1))⁻¹ • Measure.dirac (Sum.inr ()))

/-- The topological inclusion `Sum.inl` is measurable for the local
Borel sum-space structure. -/
private theorem measurableEmbedding_sumInl : MeasurableEmbedding (Sum.inl : E → E ⊕ Unit) :=
  IsOpenEmbedding.inl.measurableEmbedding

/-- The `Sum.inl` pushforward of a finite measure has the same total
mass as the original measure. -/
private theorem finiteMeasureCemeteryMapInl_univ (μ : MeasureTheory.FiniteMeasure E) :
    Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E) Set.univ = ENNReal.ofNNReal μ.mass := by
  -- Proof comment: evaluate the pushforward on `univ` by pulling `univ` back through the
  -- measurable embedding `Sum.inl`.
  rw [MeasurableEmbedding.map_apply measurableEmbedding_sumInl (μ : Measure E) Set.univ]
  simp [FiniteMeasure.ennreal_mass]

/-- Bounded-continuous integrals transport across the cemetery inclusion
`Sum.inl`. -/
private theorem integral_map_sumInl_boundedContinuous (g : (E ⊕ Unit) →ᵇ ℝ)
    (μ : MeasureTheory.FiniteMeasure E) :
    ∫ z, g z ∂(Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E)) =
      ∫ x, g (Sum.inl x) ∂((μ : Measure E)) := by
  -- Proof comment: this is the standard `integral_map` rewrite for the measurable inclusion.
  simpa using
    (MeasureTheory.integral_map measurableEmbedding_sumInl.measurable.aemeasurable
      (show AEStronglyMeasurable (fun z : E ⊕ Unit ↦ g z)
          (Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E)) from
        g.continuous.aestronglyMeasurable))

namespace FiniteMeasure

open Set
open scoped NNReal

/-- Encode a subprobability finite measure as a probability measure on
`E ⊕ Unit` by adding the missing mass at the cemetery point. -/
private noncomputable def subprobabilityCemeteryMeasure (μ : FiniteMeasure E) :
    Measure (E ⊕ Unit) :=
  Measure.map Sum.inl (μ : Measure E) + (1 - μ.mass) • Measure.dirac (Sum.inr ())

/-- The cemetery encoding has total mass one whenever the original mass
is at most one. -/
private theorem subprobabilityCemeteryMeasure_univ (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1) :
    subprobabilityCemeteryMeasure μ Set.univ = 1 := by
  -- Proof comment: the missing mass is exactly `1 - μ.mass`, so the total mass becomes `1`.
  rw [subprobabilityCemeteryMeasure, Measure.add_apply]
  · rw [Measure.smul_apply,
      Measure.map_apply measurableEmbedding_sumInl.measurable
        (by simp : MeasurableSet (Set.univ : Set (E ⊕ Unit))),
      Measure.dirac_apply_of_mem]
    · change (μ : Measure E) Set.univ + (((1 - μ.mass : NNReal) : ℝ≥0∞) * 1) = 1
      rw [mul_one]
      simpa [FiniteMeasure.ennreal_mass] using
        congrArg (fun t : NNReal => (t : ℝ≥0∞)) (add_tsub_cancel_of_le hμ)
    · simp

/-- Bundle the cemetery measure as a probability measure. -/
private noncomputable def encodeSubprobability (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1) :
    ProbabilityMeasure (E ⊕ Unit) :=
  ⟨subprobabilityCemeteryMeasure μ,
    MeasureTheory.isProbabilityMeasure_iff.2 <| subprobabilityCemeteryMeasure_univ μ hμ⟩

/-- Integrating a bounded continuous test against the encoded
probability measure splits into the `E` part plus the cemetery atom. -/
private theorem integral_encodeSubprobability
    (g : BoundedContinuousFunction (E ⊕ Unit) ℝ)
    (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1) :
    ∫ z, g z ∂(encodeSubprobability μ hμ : Measure (E ⊕ Unit)) =
      ∫ x, inlRestrictedTest g x ∂((μ : Measure E)) + (1 - (μ.mass : ℝ)) * g (Sum.inr ()) := by
  -- Proof comment: expand the encoded measure into the pushed-forward `E` part and the cemetery
  -- atom, then rewrite each contribution explicitly.
  have h_map0 :
      Integrable g (Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E)) := by
    simpa using g.integrable (Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E))
  have h_dirac0 : Integrable g (Measure.dirac (Sum.inr ())) := by
    simpa using g.integrable (Measure.dirac (Sum.inr ()))
  have h_map :
      Integrable g (Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E)) := h_map0
  have h_dirac :
      Integrable g ((1 - μ.mass) • Measure.dirac (Sum.inr ())) := by
    simpa using g.integrable ((1 - μ.mass) • Measure.dirac (Sum.inr ()))
  change
    ∫ z, g z ∂subprobabilityCemeteryMeasure μ =
      ∫ x, inlRestrictedTest g x ∂((μ : Measure E)) + (1 - (μ.mass : ℝ)) * g (Sum.inr ())
  calc
    ∫ z, g z ∂subprobabilityCemeteryMeasure μ
        = ∫ z, g z ∂(Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E)) +
            ∫ z, g z ∂((1 - μ.mass) • Measure.dirac (Sum.inr ())) := by
              rw [subprobabilityCemeteryMeasure, integral_add_measure h_map h_dirac]
    _ = ∫ x, g (Sum.inl x) ∂((μ : Measure E)) +
          (((1 - μ.mass : NNReal) : ℝ)) * g (Sum.inr ()) := by
            have hsmul :
                ∫ z, g z ∂((1 - μ.mass) • Measure.dirac (Sum.inr ())) =
                  (((1 - μ.mass : NNReal) : ℝ)) * g (Sum.inr ()) := by
              change
                (∫ z, g z ∂((((1 - μ.mass : NNReal) : ℝ≥0∞) • Measure.dirac (Sum.inr ())))) =
                  (((1 - μ.mass : NNReal) : ℝ)) * g (Sum.inr ())
              rw [integral_smul_measure, integral_dirac]
              rfl
            rw [integral_map_sumInl_boundedContinuous, hsmul]
    _ = ∫ x, inlRestrictedTest g x ∂((μ : Measure E)) +
          (((1 - μ.mass : NNReal) : ℝ)) * g (Sum.inr ()) := by
            have hinl : (fun x : E ↦ g (Sum.inl x)) = fun x : E ↦ inlRestrictedTest g x := by
              funext x
              rfl
            rw [hinl]
  have htsub :
      (((1 - μ.mass : NNReal) : ℝ)) = 1 - (μ.mass : ℝ) := by
    simpa using (NNReal.coe_sub hμ)
  simp [htsub]

/-- For zero-at-cemetery tests, the cemetery encoding preserves the
original bounded-continuous integral exactly. -/
private theorem integral_encodeSubprobability_cemeteryExtendedTest
    (f : BoundedContinuousFunction E ℝ)
    (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1) :
    ∫ z, cemeteryExtendedTest f z ∂(encodeSubprobability μ hμ : Measure (E ⊕ Unit)) =
      ∫ x, f x ∂((μ : Measure E)) := by
  -- Proof comment: the cemetery contribution disappears because the extension is zero there.
  simpa using integral_encodeSubprobability (cemeteryExtendedTest f) μ hμ

/-- Decoding a probability measure on `E ⊕ Unit` by restricting to the
`Sum.inl` coordinate recovers bounded-continuous integrals through the cemetery extension. -/
private theorem integral_decodeSubprobability
    (f : BoundedContinuousFunction E ℝ)
    (π : ProbabilityMeasure (E ⊕ Unit)) :
    ∫ x, f x ∂((π.toFiniteMeasure.comap Sum.inl : FiniteMeasure E) : Measure E) =
      ∫ z, cemeteryExtendedTest f z ∂((π : Measure (E ⊕ Unit))) := by
  let ν : FiniteMeasure E := π.toFiniteMeasure.comap Sum.inl
  have hMap :
      Measure.map (Sum.inl : E → E ⊕ Unit) (ν : Measure E) =
        Measure.restrict (π : Measure (E ⊕ Unit)) (Set.range (Sum.inl : E → E ⊕ Unit)) := by
    -- Proof comment: pushing the `Sum.inl` comap forward identifies it with restriction to the
    -- `Sum.inl` copy of `E`.
    simpa [ν] using
      (MeasurableEmbedding.map_comap measurableEmbedding_sumInl (π : Measure (E ⊕ Unit)))
  have hRestrict :
      ∫ z, cemeteryExtendedTest f z
          ∂(Measure.restrict (π : Measure (E ⊕ Unit)) (Set.range (Sum.inl : E → E ⊕ Unit))) =
        ∫ z, cemeteryExtendedTest f z ∂((π : Measure (E ⊕ Unit))) := by
    -- Proof comment: the cemetery extension is already zero away from the `Sum.inl` range.
    rw [← integral_indicator measurableEmbedding_sumInl.measurableSet_range]
    refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
    rcases z with z | u
    · simp
    · simp [cemeteryExtendedTest]
  calc
    ∫ x, f x ∂((ν : Measure E))
        = ∫ x, cemeteryExtendedTest f (Sum.inl x) ∂((ν : Measure E)) := by simp
    _ = ∫ z, cemeteryExtendedTest f z ∂(Measure.map (Sum.inl : E → E ⊕ Unit) (ν : Measure E)) := by
      symm
      exact integral_map_sumInl_boundedContinuous (cemeteryExtendedTest f) ν
    _ = ∫ z, cemeteryExtendedTest f z
          ∂(Measure.restrict (π : Measure (E ⊕ Unit)) (Set.range (Sum.inl : E → E ⊕ Unit))) := by
      rw [hMap]
    _ = ∫ z, cemeteryExtendedTest f z ∂((π : Measure (E ⊕ Unit))) := hRestrict

/-- The cemetery encoding records the complement of a measurable set in
`E` exactly as the complement of its lifted compact together with the cemetery point. -/
private theorem encodeSubprobability_apply_liftedCompl
    (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1) {A : Set E} (hA : MeasurableSet A) :
    (encodeSubprobability μ hμ : Measure (E ⊕ Unit)) (((Sum.inl '' A) ∪ {Sum.inr ()})ᶜ) =
      (μ : Measure E) Aᶜ := by
  -- Proof comment: the lifted complement contains no cemetery mass, and the `Sum.inl`
  -- pushforward sees exactly the original complement of `A`.
  change subprobabilityCemeteryMeasure μ (((Sum.inl '' A) ∪ {Sum.inr ()})ᶜ) =
    (μ : Measure E) Aᶜ
  have hpre :
      (Sum.inl : E → E ⊕ Unit) ⁻¹' (((Sum.inl '' A) ∪ {Sum.inr ()})ᶜ) = Aᶜ := by
    ext x
    simp
  have hLiftedMeas : MeasurableSet (((Sum.inl '' A) ∪ {Sum.inr ()})ᶜ) :=
    ((measurableEmbedding_sumInl.measurableSet_image' hA).union
      (measurableSet_singleton (Sum.inr ()))).compl
  have hdirac :
      Measure.dirac (Sum.inr ()) (((Sum.inl '' A) ∪ {Sum.inr ()})ᶜ) = 0 := by
    simp
  rw [subprobabilityCemeteryMeasure, Measure.add_apply, Measure.smul_apply,
    Measure.map_apply measurableEmbedding_sumInl.measurable hLiftedMeas, hpre, hdirac]
  simp

/-- Weak convergence of subprobability finite measures implies weak
convergence of their cemetery encodings. -/
private theorem tendsto_encodeSubprobability_of_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → FiniteMeasure E} {μ : FiniteMeasure E}
    (hμs : ∀ i, (μs i).mass ≤ 1) (hμ : μ.mass ≤ 1)
    (h : Tendsto μs F (𝓝 μ)) :
    Tendsto (fun i ↦ encodeSubprobability (μs i) (hμs i)) F (𝓝 (encodeSubprobability μ hμ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hIntegral :
      Tendsto (fun i ↦ ∫ x, inlRestrictedTest g x ∂((μs i : FiniteMeasure E) : Measure E)) F
        (𝓝 (∫ x, inlRestrictedTest g x ∂((μ : Measure E)))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h) (inlRestrictedTest g)
  have hMass :
      Tendsto (fun i ↦ 1 - ((μs i).mass : ℝ)) F (𝓝 (1 - (μ.mass : ℝ))) :=
    (((continuous_const : Continuous fun _ : FiniteMeasure E => (1 : ℝ)).sub
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)).continuousAt.tendsto).comp h
  simpa [integral_encodeSubprobability, hμ, hIntegral, hMass] using hIntegral.add
    (hMass.mul tendsto_const_nhds)

/-- The cemetery encoding of a family of subprobability finite measures
as probability measures on `E ⊕ Unit`. -/
private noncomputable def encodedFamily (ℱ : Set (FiniteMeasure E))
    (hℱ : ∀ μ ∈ ℱ, μ.mass ≤ 1) : Set (ProbabilityMeasure (E ⊕ Unit)) :=
  Set.range (fun μ : ℱ ↦ encodeSubprobability μ.1 (hℱ μ.1 μ.2))

/-- In a metric space, a set whose every sequence admits a convergent
subsequence has compact closure. -/
private theorem isCompact_closure_of_subsequence_property {α : Type*} [PseudoMetricSpace α]
    (s : Set α)
    (hs : ∀ x : ℕ → α, (∀ n, x n ∈ s) →
      ∃ a : α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)) :
    IsCompact (closure s) := by
  have hseq : IsSeqCompact (closure s) := by
    intro y hy
    have hchoose :
        ∀ n : ℕ, ∃ x : α, x ∈ s ∧ dist (y n) x < ((n : ℝ) + 1)⁻¹ := by
      intro n
      exact (Metric.mem_closure_iff.mp (hy n)) (((n : ℝ) + 1)⁻¹) (by positivity)
    choose x hx_mem hx_dist using hchoose
    obtain ⟨a, φ, hφ, hxtendsto⟩ := hs x hx_mem
    have hdist_zero :
        Tendsto (fun n ↦ dist ((x ∘ φ) n) ((y ∘ φ) n)) atTop (𝓝 0) := by
      have hbound :
          ∀ n : ℕ, dist ((x ∘ φ) n) ((y ∘ φ) n) ≤ (((φ n + 1 : ℕ) : ℝ)⁻¹) := by
        intro n
        calc
          dist ((x ∘ φ) n) ((y ∘ φ) n) = dist (y (φ n)) (x (φ n)) := by
            simp [Function.comp, dist_comm]
          _ ≤ (((φ n + 1 : ℕ) : ℝ)⁻¹) := by
            simpa [Nat.cast_add, Nat.cast_one] using (hx_dist (φ n)).le
      have hzero :
          Tendsto (fun n : ℕ ↦ (((φ n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
        have hbase :
            Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
          have hadd : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop := by
            change Tendsto (Nat.cast ∘ fun n : ℕ ↦ n + 1) atTop atTop
            exact
              (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).comp
                (tendsto_add_atTop_nat 1)
          exact tendsto_inv_atTop_zero.comp hadd
        exact hbase.comp hφ.tendsto_atTop
      exact squeeze_zero (fun n ↦ dist_nonneg) hbound hzero
    have hytendsto : Tendsto (y ∘ φ) atTop (𝓝 a) :=
      tendsto_of_tendsto_of_dist hxtendsto hdist_zero
    have ha_closure : a ∈ closure s := by
      apply isClosed_closure.mem_of_tendsto hxtendsto
      exact Filter.Eventually.of_forall fun n ↦ subset_closure (hx_mem (φ n))
    exact ⟨a, ha_closure, φ, hφ, hytendsto⟩
  simpa [isCompact_iff_isSeqCompact] using hseq

omit [BorelSpace E] in
/-- A tight family admits compact control sets with geometric complement
bounds. -/
private theorem exists_geometricCompactControl
    (ℱ : Set (FiniteMeasure E))
    (h_tight : IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' ℱ)) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧ Monotone K ∧
      ∀ n, ∀ μ ∈ ℱ, (μ : Measure E) (K n)ᶜ ≤ ((1 / 2 : ENNReal) ^ n) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h_tight
  have hpos : ∀ n, 0 < ((1 / 2 : ENNReal) ^ n) := by
    intro n
    simp [pos_iff_ne_zero]
  choose K0 hKcompact0 hKbound0 using fun n ↦ h_tight (((1 / 2 : ENNReal) ^ n)) (hpos n)
  let K : ℕ → Set E := fun n ↦ ⋃ i ∈ Iic n, K0 i
  refine ⟨K, ?_, ?_, ?_⟩
  · intro n
    exact (finite_Iic n).isCompact_biUnion fun i _ ↦ hKcompact0 i
  · intro n m hnm
    simp only [K, mem_Iic, iUnion_subset_iff]
    intro i hi
    exact subset_biUnion_of_mem (show i ≤ m from hi.trans hnm)
  · intro n μ hμ
    calc
      (μ : Measure E) (K n)ᶜ ≤ (μ : Measure E) (K0 n)ᶜ := by
        gcongr
        simp only [K, mem_Iic]
        exact subset_biUnion_of_mem (show n ≤ n by simp)
      _ ≤ ((1 / 2 : ENNReal) ^ n) := hKbound0 n _ ⟨μ, hμ, rfl⟩

/-- Pulling a finite measure back to a closed subtype and then pushing it
forward along the subtype inclusion recovers the original measure when the complement has zero
mass. -/
private theorem map_comap_subtypeVal_of_null_compl
    {S : Set E} (hS : IsClosed S) (μ : FiniteMeasure E) (hμ : (μ : Measure E) Sᶜ = 0) :
    (μ.comap (Subtype.val : S → E)).map (Subtype.val : S → E) = μ := by
  -- Proof comment: `map_comap_subtype_coe` rewrites the round-trip as a restriction to `S`, and
  -- the support assumption says that this restriction is already the original measure.
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_comap,
    map_comap_subtype_coe hS.measurableSet, Measure.restrict_eq_self_of_ae_mem hμ]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The closure of a countable union of compact control sets is
separable. -/
private theorem isSeparable_closure_iUnion_of_isCompact
    (K : ℕ → Set E) (hK : ∀ n, IsCompact (K n)) :
    TopologicalSpace.IsSeparable (closure (⋃ n, K n)) := by
  -- Proof comment: countable unions of separable compact sets stay separable, and closure preserves
  -- separability.
  exact (TopologicalSpace.IsSeparable.iUnion fun n ↦ (hK n).isSeparable).closure

omit [BorelSpace E] in
/-- Geometric escape bounds force zero mass outside the closed support
generated by the compact controls. -/
private theorem measure_compl_closure_iUnion_eq_zero
    (ℱ : Set (FiniteMeasure E)) (K : ℕ → Set E)
    (hKbound : ∀ n, ∀ μ ∈ ℱ, (μ : Measure E) (K n)ᶜ ≤ ((1 / 2 : ENNReal) ^ n))
    (μ : FiniteMeasure E) (hμ : μ ∈ ℱ) :
    (μ : Measure E) (closure (⋃ n, K n))ᶜ = 0 := by
  have hle : ∀ n, (μ : Measure E) (closure (⋃ n, K n))ᶜ ≤ ((1 / 2 : ENNReal) ^ n) := by
    intro n
    refine le_trans (measure_mono ?_) (hKbound n μ hμ)
    intro x hx
    have hx' : x ∉ closure (⋃ n, K n) := hx
    have hx'' : x ∉ K n := by
      intro hxK
      exact hx' <| subset_closure <| mem_iUnion.mpr ⟨n, hxK⟩
    simpa using hx''
  refine le_antisymm ?_ bot_le
  have hpow : Tendsto (fun n ↦ ((1 / 2 : ENNReal) ^ n)) atTop (𝓝 0) := by
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hpow hle

/-- Every sequence in the encoded family admits a convergent
subsequence. -/
private theorem encodedFamilySubsequenceProperty [PolishSpace E]
    (ℱ : Set (FiniteMeasure E)) (hℱ : ∀ μ ∈ ℱ, μ.mass ≤ 1)
    (h_seq : ∀ μs : ℕ → FiniteMeasure E, (∀ n, μs n ∈ ℱ) →
      ∃ μ : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ)) :
    ∀ πs : ℕ → ProbabilityMeasure (E ⊕ Unit), (∀ n, πs n ∈ encodedFamily ℱ hℱ) →
      ∃ π : ProbabilityMeasure (E ⊕ Unit), ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (πs ∘ φ) atTop (𝓝 π) := by
  intro πs hπs
  have hrepr :
      ∀ n, ∃ μ : ℱ, πs n = encodeSubprobability μ.1 (hℱ μ.1 μ.2) := by
    intro n
    rcases hπs n with ⟨μ, hμ⟩
    exact ⟨μ, hμ.symm⟩
  choose μs hμs using hrepr
  obtain ⟨μ, φ, hφ, hμ_tendsto⟩ := h_seq (fun n ↦ (μs n).1) (fun n ↦ (μs n).2)
  have hμ_mass : μ.mass ≤ 1 := by
    let S : Set (FiniteMeasure E) := {ν : FiniteMeasure E | ν.mass ≤ 1}
    have hS_closed : IsClosed S := isClosed_le FiniteMeasure.continuous_mass continuous_const
    have hS_eventually : ∀ᶠ n in atTop, (μs (φ n)).1 ∈ S := by
      exact Filter.Eventually.of_forall fun n ↦ hℱ (μs (φ n)).1 (μs (φ n)).2
    exact hS_closed.mem_of_tendsto hμ_tendsto hS_eventually
  refine ⟨encodeSubprobability μ hμ_mass, φ, hφ, ?_⟩
  -- Proof comment: once the underlying finite measures converge, the cemetery encoding preserves
  -- the convergence and identifies the encoded subsequence with `πs ∘ φ`.
  have hencode :
      Tendsto (fun n ↦ encodeSubprobability ((μs (φ n)).1) (hℱ (μs (φ n)).1 (μs (φ n)).2))
        atTop (𝓝 (encodeSubprobability μ hμ_mass)) := by
    exact tendsto_encodeSubprobability_of_tendsto
      (μs := fun n ↦ (μs (φ n)).1)
      (hμs := fun n ↦ hℱ (μs (φ n)).1 (μs (φ n)).2) hμ_mass hμ_tendsto
  have hcomp :
      (fun n ↦ encodeSubprobability ((μs (φ n)).1) (hℱ (μs (φ n)).1 (μs (φ n)).2)) = πs ∘ φ := by
    funext n
    exact (hμs (φ n)).symm
  rw [hcomp] at hencode
  exact hencode

/-- The closure of the encoded family is compact. -/
private theorem encodedCompactClosure_ofSequentialCompactFamily [PolishSpace E]
    (ℱ : Set (FiniteMeasure E)) (hℱ : ∀ μ ∈ ℱ, μ.mass ≤ 1)
    (h_seq : ∀ μs : ℕ → FiniteMeasure E, (∀ n, μs n ∈ ℱ) →
      ∃ μ : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ)) :
    IsCompact (closure (encodedFamily ℱ hℱ)) := by
  -- Local instance justification (defeq pin): the distance argument uses a metric inducing the given weak topology.
  letI : MetricSpace (ProbabilityMeasure (E ⊕ Unit)) := TopologicalSpace.metrizableSpaceMetric _
  -- Proof comment: the encoded family is sequentially precompact by hypothesis, and metric spaces
  -- turn this into compactness of the closure.
  refine isCompact_closure_of_subsequence_property (s := encodedFamily ℱ hℱ) ?_
  exact encodedFamilySubsequenceProperty ℱ hℱ h_seq

omit [MeasurableSpace E] [BorelSpace E] in
/-- A compact-closure family of probability measures is tight after
forgetting to ambient measures. -/
private theorem tightMeasureView_of_isCompactClosure [PolishSpace E]
    {T : Set (ProbabilityMeasure (E ⊕ Unit))} (hcompactT : IsCompact (closure T)) :
    IsTightMeasureSet
      {((π : ProbabilityMeasure (E ⊕ Unit)) : Measure (E ⊕ Unit)) | π ∈ T} := by
  -- Proof comment: this is exactly the owner compact-closure-to-tightness theorem on
  -- `ProbabilityMeasure (E ⊕ Unit)`.
  -- Local instance justification (defeq pin): the probability tightness theorem needs a complete metric inducing the given Polish sum topology.
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable (E ⊕ Unit)
  exact MeasureTheory.isTightMeasureSet_of_isCompact_closure (S := T) hcompactT

/-- Compact control on the cemetery-encoded family pulls back along
`Sum.inl` to compact control on the original family. -/
private theorem compactPullbackEscapeBound
    (ℱ : Set (FiniteMeasure E)) (hℱ : ∀ μ ∈ ℱ, μ.mass ≤ 1)
    {K' : Set (E ⊕ Unit)} (hK' : IsCompact K')
    {r : ℝ≥0∞}
    (hbound : ∀ μ (hμ : μ ∈ ℱ),
      (encodeSubprobability μ (hℱ μ hμ) : Measure (E ⊕ Unit)) K'ᶜ ≤ r) :
    ∃ K : Set E, IsCompact K ∧ ∀ μ ∈ ℱ, (μ : Measure E) Kᶜ ≤ r := by
  refine ⟨(Sum.inl : E → E ⊕ Unit) ⁻¹' K', ?_, ?_⟩
  · -- Proof comment: preimages of compact sets along the closed embedding `Sum.inl` stay compact.
    exact Topology.IsClosedEmbedding.inl.isCompact_preimage hK'
  · intro μ hμ
    have hKmeas : MeasurableSet ((Sum.inl : E → E ⊕ Unit) ⁻¹' K') :=
      continuous_inl.measurable hK'.measurableSet
    have hsubset :
        (((Sum.inl '' ((Sum.inl : E → E ⊕ Unit) ⁻¹' K')) ∪ {Sum.inr ()})ᶜ) ⊆ K'ᶜ := by
      intro z hz hKz
      rcases z with x | u
      · exact hz (Or.inl ⟨x, hKz, rfl⟩)
      · exact hz (Or.inr (by simp))
    -- Proof comment: the lifted complement computes the original escape mass exactly, and the
    -- lifted compact contains `K'` after adjoining the cemetery point.
    calc
      (μ : Measure E) (((Sum.inl : E → E ⊕ Unit) ⁻¹' K')ᶜ)
          = (encodeSubprobability μ (hℱ μ hμ) : Measure (E ⊕ Unit))
              (((Sum.inl '' ((Sum.inl : E → E ⊕ Unit) ⁻¹' K')) ∪ {Sum.inr ()})ᶜ) := by
                symm
                simpa using
                  encodeSubprobability_apply_liftedCompl
                    μ (hℱ μ hμ) (A := ((Sum.inl : E → E ⊕ Unit) ⁻¹' K')) hKmeas
      _ ≤ (encodeSubprobability μ (hℱ μ hμ) : Measure (E ⊕ Unit)) K'ᶜ := measure_mono hsubset
      _ ≤ r := hbound μ hμ

-- Proof sketch: apply tightness to the range of an arbitrary sequence in `ℱ` to obtain compact
-- sets with uniformly small complement mass, then use the Prokhorov compactness argument for
-- subprobability finite measures to extract a weakly convergent subsequence.
/-- On a metric Borel space, every sequence in a tight family of finite measures of mass at most
one has a weakly convergent subsequence with a limit in the ambient space of finite measures. -/
theorem exists_tendsto_subseq_of_isTightMeasureSet
    {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    (ℱ : Set (FiniteMeasure E)) (hℱ : ∀ μ ∈ ℱ, μ.mass ≤ 1)
    (h_tight : IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' ℱ)) :
    ∀ μs : ℕ → FiniteMeasure E, (∀ n, μs n ∈ ℱ) →
      ∃ μ : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  intro μs hμs
  -- Reduce to a closed separable support and apply probability compactness on its cemetery sum.
  obtain ⟨K, hKcompact, hKmono, hKbound⟩ := exists_geometricCompactControl ℱ h_tight
  let S : Set E := closure (⋃ n, K n)
  have hS_closed : IsClosed S := isClosed_closure
  have hS_sep : TopologicalSpace.IsSeparable S :=
    isSeparable_closure_iUnion_of_isCompact K hKcompact
  have hS_zero : ∀ μ ∈ ℱ, (μ : Measure E) Sᶜ = 0 := by
    intro μ hμ
    exact measure_compl_closure_iUnion_eq_zero ℱ K hKbound μ hμ
  let f : S → E := Subtype.val
  have hf : Topology.IsClosedEmbedding f := Topology.IsClosedEmbedding.subtypeVal hS_closed
  have hf_meas : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hS_closed.measurableSet
  let L : ℕ → Set S := fun n ↦ f ⁻¹' K n
  have hLcompact : ∀ n, IsCompact (L n) := by
    intro n
    exact hf.isCompact_preimage (hKcompact n)
  have hLmono : Monotone L := by
    intro n m hnm
    exact preimage_mono (hKmono hnm)
  let νs : ℕ → FiniteMeasure S := fun n ↦ (μs n).comap f
  have hνs_mass : ∀ n, (νs n).mass ≤ 1 := by
    intro n
    exact (FiniteMeasure.mass_comap_le f (μs n)).trans (hℱ _ (hμs n))
  have hνs_support : ∀ n, (νs n).map f = μs n := by
    intro n
    exact map_comap_subtypeVal_of_null_compl hS_closed (μs n) (hS_zero _ (hμs n))
  have hLbound :
      ∀ n m, ((νs m : FiniteMeasure S) : Measure S) ((L n)ᶜ) ≤ ((1 / 2 : ENNReal) ^ n) := by
    intro n m
    -- Proof comment: pushing `νs m` forward along the subtype inclusion rewrites the subtype
    -- complement exactly as the original compact-control complement on `K n`.
    calc
      ((νs m : FiniteMeasure S) : Measure S) ((L n)ᶜ)
          = (((νs m).map f : FiniteMeasure E) : Measure E) (K n)ᶜ := by
              simpa [L, f, FiniteMeasure.toMeasure_map] using
                (hf_meas.map_apply (((νs m : FiniteMeasure S) : Measure S)) ((K n)ᶜ)).symm
      _ = (μs m : Measure E) (K n)ᶜ := by rw [hνs_support m]
      _ ≤ ((1 / 2 : ENNReal) ^ n) := hKbound n (μs m) (hμs m)
  let A : ℕ → Set (S ⊕ Unit) := fun n ↦ (Sum.inl '' L n) ∪ {Sum.inr ()}
  have hAcompact : ∀ n, IsCompact (A n) := by
    intro n
    exact (hLcompact n).image continuous_inl |>.union isCompact_singleton
  have hAmono : Monotone A := by
    intro n m hnm
    refine union_subset_union ?_ Subset.rfl
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, hLmono hnm hx, rfl⟩
  let πs : ℕ → ProbabilityMeasure (S ⊕ Unit) :=
    fun n ↦ encodeSubprobability (νs n) (hνs_mass n)
  have hπs_mem :
      ∀ n, πs n ∈ {π : ProbabilityMeasure (S ⊕ Unit) | ∀ m, π (A m)ᶜ ≤ ((1 / 2 : NNReal) ^ m)} := by
    intro n m
    -- Proof comment: the cemetery encoding turns the subtype compact-control estimate into the
    -- exact lifted-compact estimate needed by probability-measure Prokhorov compactness.
    refine (show ((πs n) (A m)ᶜ : NNReal) ≤ ((1 / 2 : NNReal) ^ m) from ?_)
    have hbound :
        ((((πs n) (A m)ᶜ : NNReal) : ℝ≥0∞)) ≤
          ((((1 / 2 : NNReal) ^ m : NNReal) : ℝ≥0∞)) := by
      calc
        ((((πs n) (A m)ᶜ : NNReal) : ℝ≥0∞))
            = ((πs n : Measure (S ⊕ Unit)) ((A m)ᶜ) : ℝ≥0∞) := by
                simp [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        _
            = ((νs n : FiniteMeasure S) : Measure S) ((L m)ᶜ) := by
                simpa [πs, A] using
                  encodeSubprobability_apply_liftedCompl
                    (νs n) (hνs_mass n) (hLcompact m).measurableSet
        _ ≤ ((1 / 2 : ENNReal) ^ m) := hLbound m n
        _ = ((((1 / 2 : NNReal) ^ m : NNReal) : ℝ≥0∞)) := by norm_num
    exact ENNReal.coe_le_coe.mp hbound
  let u : ℕ → ℝ≥0 := fun n ↦ ((1 / 2 : ℝ≥0) ^ n)
  have hu : Tendsto u atTop (𝓝 (0 : ℝ≥0)) := by
    simpa [u] using NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) (by norm_num)
  have hcompact :
      IsCompact {π : ProbabilityMeasure (S ⊕ Unit) | ∀ n, π (A n)ᶜ ≤ u n} := by
    -- Proof comment: the encoded sequence lies in the standard compact Prokhorov class on the
    -- separable support-plus-cemetery space.
    exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := u) hu hAcompact (Or.inr hAmono)
  -- Local instance justification (proof-local temporary data): separability of the closed support supplies weak metrizability for the subsequence extraction.
  letI : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
  obtain ⟨π, hπ_mem, φ, hφ, hπ_tendsto⟩ := hcompact.tendsto_subseq hπs_mem
  let ν : FiniteMeasure S := π.toFiniteMeasure.comap Sum.inl
  have hν_tendsto : Tendsto (νs ∘ φ) atTop (𝓝 ν) := by
    -- Proof comment: convergence of the encoded probabilities transfers back to convergence of the
    -- original finite measures by testing against cemetery-extended bounded continuous functions.
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have htest :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ_tendsto)
        (cemeteryExtendedTest g)
    rw [show ∫ x, g x ∂((ν : FiniteMeasure S) : Measure S) =
        ∫ z, cemeteryExtendedTest g z ∂((π : Measure (S ⊕ Unit))) by
          simpa [ν] using integral_decodeSubprobability g π]
    simpa [πs, Function.comp, integral_encodeSubprobability_cemeteryExtendedTest] using htest
  refine ⟨ν.map f, φ, hφ, ?_⟩
  have hmap_tendsto :
      Tendsto (fun n ↦ (νs (φ n)).map f) atTop (𝓝 (ν.map f)) := by
    -- Proof comment: continuity of pushforward along the subtype inclusion transports the compact
    -- subsequence convergence back to `FiniteMeasure E`.
    exact ((FiniteMeasure.continuous_map (f := f) continuous_subtype_val).tendsto ν).comp
      hν_tendsto
  change Tendsto (fun n ↦ μs (φ n)) atTop (𝓝 (ν.map f))
  simpa only [hνs_support] using hmap_tendsto

-- Proof sketch: assuming `E` is Polish, use the sequential compactness hypothesis to obtain a
-- weak limit from any carefully chosen sequence in `ℱ`, apply the Polish-space tightness of single
-- finite measures together with Portmanteau control on closed complements, and derive uniform
-- compact containment for the whole family.
/-- on a Polish space, a weakly relatively sequentially compact family of
finite measures of mass at most one is tight when the weak subsequential limits are taken in
the ambient space of finite measures. -/
theorem isTightMeasureSet_of_exists_tendsto_subseq
    {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [PolishSpace E]
    (ℱ : Set (FiniteMeasure E)) (hℱ : ∀ μ ∈ ℱ, μ.mass ≤ 1)
    (h_seq : ∀ μs : ℕ → FiniteMeasure E, (∀ n, μs n ∈ ℱ) →
      ∃ μ : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ)) :
    IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' ℱ) := by
  -- Obtain a compact witness on the cemetery sum and pull it back along `Sum.inl`.
  rw [FiniteMeasure.tight_family_iff_forall_exists_isCompact_measure_compl_lt]
  intro ε hε
  let T : Set (ProbabilityMeasure (E ⊕ Unit)) := encodedFamily ℱ hℱ
  let Tview : Set (Measure (E ⊕ Unit)) :=
    {((π : ProbabilityMeasure (E ⊕ Unit)) : Measure (E ⊕ Unit)) | π ∈ T}
  have hcompactT : IsCompact (closure T) := by
    simpa [T] using encodedCompactClosure_ofSequentialCompactFamily ℱ hℱ h_seq
  have htightEncoded : IsTightMeasureSet Tview := by
    have htightT : IsTightMeasureSet
        {((π : ProbabilityMeasure (E ⊕ Unit)) : Measure (E ⊕ Unit)) | π ∈ T} :=
      tightMeasureView_of_isCompactClosure (T := T) hcompactT
    -- Proof comment: `Tview` is the owner-level measure view of the encoded probability family.
    simpa [Tview] using htightT
  have hεhalf : 0 < ENNReal.ofReal (ε / 2) := by
    positivity
  obtain ⟨K', hK'compact, hK'bound⟩ :=
    (MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htightEncoded)
      (ENNReal.ofReal (ε / 2)) hεhalf
  have hencodedBound :
      ∀ μ (hμ : μ ∈ ℱ),
        (encodeSubprobability μ (hℱ μ hμ) : Measure (E ⊕ Unit)) K'ᶜ ≤
          ENNReal.ofReal (ε / 2) := by
    intro μ hμ
    have hmemTview :
        (encodeSubprobability μ (hℱ μ hμ) : Measure (E ⊕ Unit)) ∈ Tview := by
      refine ⟨encodeSubprobability μ (hℱ μ hμ), ?_, rfl⟩
      exact ⟨⟨μ, hμ⟩, rfl⟩
    exact hK'bound _ hmemTview
  obtain ⟨K, hKcompact, hKbound⟩ :=
    compactPullbackEscapeBound ℱ hℱ hK'compact hencodedBound
  refine ⟨K, hKcompact, ?_⟩
  intro μ hμ
  -- Proof comment: the encoded witness is requested at scale `ε / 2`, so the pulled-back
  -- estimate is automatically strict at scale `ε`.
  exact (hKbound μ hμ).trans_lt <| by
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by nlinarith)

/-- Prokhorov's criterion for finite measures of mass at most one on a Polish metric Borel space.
Their underlying measures form a tight family if and only if every sequence in the family has
a weakly convergent subsequence with a limit in the ambient space of finite measures. -/
theorem isTightMeasureSet_iff_exists_tendsto_subseq
    {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E] [PolishSpace E]
    (ℱ : Set (FiniteMeasure E)) (hℱ : ∀ μ ∈ ℱ, μ.mass ≤ 1) :
    IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' ℱ) ↔
      (∀ μs : ℕ → FiniteMeasure E, (∀ n, μs n ∈ ℱ) →
        ∃ μ : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ)) :=
  ⟨exists_tendsto_subseq_of_isTightMeasureSet ℱ hℱ,
    isTightMeasureSet_of_exists_tendsto_subseq ℱ hℱ⟩

end FiniteMeasure

/-- The cemetery encoding has total mass one. -/
private theorem finiteMeasureCemeteryMeasure_univ (μ : MeasureTheory.FiniteMeasure E) :
    finiteMeasureCemeteryMeasure μ Set.univ = 1 := by
  -- Proof comment: compute the two `univ` masses separately and then cancel the normalization
  -- factor against the total mass `μ.mass + 1`.
  let a : ℝ≥0∞ := ENNReal.ofNNReal (μ.mass + 1)
  have ha0 : a ≠ 0 := by
    simp [a]
  have haTop : a ≠ ∞ := by
    simp [a]
  rw [finiteMeasureCemeteryMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    finiteMeasureCemeteryMapInl_univ]
  simp [smul_eq_mul]
  have huniv : (μ : Measure E) Set.univ = ENNReal.ofNNReal μ.mass := by
    simp [FiniteMeasure.ennreal_mass]
  rw [huniv]
  have hsum : ENNReal.ofNNReal μ.mass + 1 = ENNReal.ofNNReal (μ.mass + 1) := by
    simp
  calc
    ((μ.mass : ℝ≥0∞) + 1)⁻¹ * (μ.mass : ℝ≥0∞) + ((μ.mass : ℝ≥0∞) + 1)⁻¹
      = ((μ.mass : ℝ≥0∞) + 1)⁻¹ * (μ.mass : ℝ≥0∞) +
          ((μ.mass : ℝ≥0∞) + 1)⁻¹ * 1 := by
            rw [mul_one (((μ.mass : ℝ≥0∞) + 1)⁻¹)]
    _ = ((μ.mass : ℝ≥0∞) + 1)⁻¹ * ((μ.mass : ℝ≥0∞) + 1) := by
          rw [← mul_add]
    _ = 1 := by
          rw [hsum, ENNReal.inv_mul_cancel ha0 haTop]

private def finiteMeasureCemeteryProbability (μ : MeasureTheory.FiniteMeasure E) :
    MeasureTheory.ProbabilityMeasure (E ⊕ Unit) :=
  -- Proof comment: bundle the normalized cemetery measure together with the mass-one theorem.
  ⟨finiteMeasureCemeteryMeasure μ,
    MeasureTheory.isProbabilityMeasure_iff.2 <| finiteMeasureCemeteryMeasure_univ μ⟩

/-- On the `Sum.inl` copy of `E`, the cemetery probability is just the
normalized original finite measure. -/
private theorem finiteMeasureCemeteryProbability_apply_inl_image
    (μ : MeasureTheory.FiniteMeasure E) {s : Set E} (hs : MeasurableSet s) :
    (finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) (Sum.inl '' s) =
      ((ENNReal.ofNNReal (μ.mass + 1))⁻¹) * (μ : Measure E) s := by
  have hs' : MeasurableSet (Sum.inl '' s : Set (E ⊕ Unit)) := by
    exact measurableEmbedding_sumInl.measurableSet_image.2 hs
  -- Proof comment: only the pushed-forward `Sum.inl` part contributes on `Sum.inl '' s`; the
  -- cemetery atom at `Sum.inr ()` is disjoint from that image.
  change
    ((((ENNReal.ofNNReal (μ.mass + 1))⁻¹) •
          Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E) +
        ((ENNReal.ofNNReal (μ.mass + 1))⁻¹) • Measure.dirac (Sum.inr ()) :
          Measure (E ⊕ Unit)) (Sum.inl '' s)) =
    ((ENNReal.ofNNReal (μ.mass + 1))⁻¹) * (μ : Measure E) s
  have hmap :
      Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E) (Sum.inl '' s) =
        (μ : Measure E) s := by
    rw [MeasurableEmbedding.map_apply measurableEmbedding_sumInl (μ : Measure E) (Sum.inl '' s)]
    exact congrArg (fun t : Set E ↦ (μ : Measure E) t) <|
      Set.preimage_image_eq _ measurableEmbedding_sumInl.injective
  have hdirac :
      (Measure.dirac (Sum.inr ()) : Measure (E ⊕ Unit)) (Sum.inl '' s) = 0 := by
    simp
  calc
    ((((ENNReal.ofNNReal (μ.mass + 1))⁻¹) •
          Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E) +
        ((ENNReal.ofNNReal (μ.mass + 1))⁻¹) • Measure.dirac (Sum.inr ()) :
          Measure (E ⊕ Unit)) (Sum.inl '' s))
        = (((ENNReal.ofNNReal (μ.mass + 1))⁻¹) •
              Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E)) (Sum.inl '' s) +
            (((ENNReal.ofNNReal (μ.mass + 1))⁻¹) • Measure.dirac (Sum.inr ())) (Sum.inl '' s) := by
              simpa using
                (Measure.add_apply
                  (((ENNReal.ofNNReal (μ.mass + 1))⁻¹) •
                    Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E))
                  (((ENNReal.ofNNReal (μ.mass + 1))⁻¹) • Measure.dirac (Sum.inr ()))
                  hs')
    _ = ((ENNReal.ofNNReal (μ.mass + 1))⁻¹) * (μ : Measure E) s +
          ((ENNReal.ofNNReal (μ.mass + 1))⁻¹) * 0 := by
            rw [Measure.smul_apply, Measure.smul_apply, hmap, hdirac]
            simp [smul_eq_mul]
    _ = ((ENNReal.ofNNReal (μ.mass + 1))⁻¹) * (μ : Measure E) s := by
          simp

/-- The encoded probability integrates a bounded continuous test on
`E ⊕ Unit` as the normalized sum of the `E`-part integral and the cemetery-point value. -/
private theorem integral_finiteMeasureCemeteryProbability (g : (E ⊕ Unit) →ᵇ ℝ)
    (μ : MeasureTheory.FiniteMeasure E) :
    ∫ z, g z ∂(finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) =
      (((μ.mass : ℝ) + 1)⁻¹) *
        (∫ x, inlRestrictedTest g x ∂((μ : Measure E)) + g (Sum.inr ())) := by
  -- Proof comment: expand the cemetery measure into the pushed-forward finite-measure part and
  -- the cemetery atom, then rewrite each integral contribution separately.
  let a : ℝ≥0∞ := (ENNReal.ofNNReal (μ.mass + 1))⁻¹
  have ha :
      a.toReal = (((μ.mass : ℝ) + 1)⁻¹) := by
    have hunivToReal : (((μ : Measure E) Set.univ + 1).toReal) = ((μ.mass : ℝ) + 1) := by
      rw [ENNReal.toReal_add (measure_ne_top (μ : Measure E) Set.univ) ENNReal.one_ne_top,
        ← FiniteMeasure.ennreal_mass]
      rfl
    rw [show a = (((μ : Measure E) Set.univ + 1))⁻¹ by simp [a, FiniteMeasure.ennreal_mass],
      ENNReal.toReal_inv, hunivToReal]
  have haTop : a ≠ ∞ := by
    simp [a]
  have h_map0 :
      Integrable g (Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E)) := by
    simpa using g.integrable (Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E))
  have h_dirac0 :
      Integrable g (Measure.dirac (Sum.inr ())) := by
    simpa using g.integrable (Measure.dirac (Sum.inr ()))
  have h_map :
      Integrable g (a • Measure.map (Sum.inl : E → E ⊕ Unit) (μ : Measure E)) := by
    exact Integrable.of_measure_le_smul haTop (by intro s; simp [Measure.smul_apply]) h_map0
  have h_dirac :
      Integrable g (a • Measure.dirac (Sum.inr ())) := by
    exact Integrable.of_measure_le_smul haTop (by intro s; simp [Measure.smul_apply]) h_dirac0
  change
    ∫ z, g z ∂finiteMeasureCemeteryMeasure μ =
      (((μ.mass : ℝ) + 1)⁻¹) *
        (∫ x, inlRestrictedTest g x ∂((μ : Measure E)) + g (Sum.inr ()))
  rw [finiteMeasureCemeteryMeasure]
  rw [integral_add_measure h_map h_dirac, integral_smul_measure, integral_smul_measure,
    integral_map_sumInl_boundedContinuous, integral_dirac]
  -- Proof comment: after transporting the pushforward term, factor out the common scalar.
  rw [ha]
  simp [smul_eq_mul]
  have hinl :
      ∫ x, inlRestrictedTest g x ∂((μ : Measure E)) =
        ∫ x, g (Sum.inl x) ∂((μ : Measure E)) := by
    change ∫ x, g (Sum.inl x) ∂((μ : Measure E)) =
      ∫ x, g (Sum.inl x) ∂((μ : Measure E))
    rfl
  rw [hinl]
  ring_nf

/-- Bounded-continuous integrals against a finite measure can be
recovered from its cemetery encoding. -/
private theorem integral_eq_massAddOne_mul_cemeteryIntegral (f : E →ᵇ ℝ)
    (μ : MeasureTheory.FiniteMeasure E) :
    ∫ x, f x ∂((μ : Measure E)) =
      (((μ.mass : ℝ) + 1)) *
        ∫ z, cemeteryExtendedTest f z
          ∂(finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) := by
  -- Proof comment: specialize the cemetery integral formula to the zero-at-cemetery extension
  -- of `f`, then cancel the reciprocal factor `((μ.mass : ℝ) + 1)⁻¹`.
  have hcem :
      ∫ z, cemeteryExtendedTest f z ∂(finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) =
        (((μ.mass : ℝ) + 1)⁻¹) * ∫ x, f x ∂((μ : Measure E)) := by
    simpa using
      (integral_finiteMeasureCemeteryProbability (cemeteryExtendedTest f) μ)
  have hmassPos : 0 < ((μ.mass : ℝ) + 1) := by
    positivity
  calc
    ∫ x, f x ∂((μ : Measure E))
      = ((((μ.mass : ℝ) + 1)) * (((μ.mass : ℝ) + 1)⁻¹)) * ∫ x, f x ∂((μ : Measure E)) := by
          rw [mul_inv_cancel₀ hmassPos.ne', one_mul]
    _ = (((μ.mass : ℝ) + 1)) * ((((μ.mass : ℝ) + 1)⁻¹) * ∫ x, f x ∂((μ : Measure E))) := by
          ring
    _ = (((μ.mass : ℝ) + 1)) *
          ∫ z, cemeteryExtendedTest f z
            ∂(finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) := by
          rw [hcem]

/-- The cemetery embedding records both the total mass and the normalized
probability encoding of a finite measure. -/
private def finiteMeasureCemeteryEmbedding (μ : MeasureTheory.FiniteMeasure E) :
    NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) :=
  (μ.mass, finiteMeasureCemeteryProbability μ)

/-- The cemetery embedding is injective because its two coordinates
recover all bounded-continuous integrals of the original finite measure. -/
private theorem finiteMeasureCemeteryEmbedding_injective :
    Function.Injective
      (finiteMeasureCemeteryEmbedding :
        MeasureTheory.FiniteMeasure E →
          NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) := by
  intro μ ν hEmbedding
  have hmass : μ.mass = ν.mass := by
    exact congrArg Prod.fst hEmbedding
  have hprob :
      finiteMeasureCemeteryProbability μ = finiteMeasureCemeteryProbability ν := by
    exact congrArg Prod.snd hEmbedding
  -- Proof comment: the cemetery probability coordinate recovers every bounded-continuous integral
  -- once we multiply back by the mass coordinate.
  refine FiniteMeasure.ext_of_forall_integral_eq ?_
  intro f
  calc
    ∫ x, f x ∂((μ : Measure E)) =
        (((μ.mass : ℝ) + 1)) *
          ∫ z, cemeteryExtendedTest f z
            ∂(finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) := by
          rw [integral_eq_massAddOne_mul_cemeteryIntegral]
    _ = (((ν.mass : ℝ) + 1)) *
          ∫ z, cemeteryExtendedTest f z
            ∂(finiteMeasureCemeteryProbability ν : Measure (E ⊕ Unit)) := by
          rw [hmass, hprob]
    _ = ∫ x, f x ∂((ν : Measure E)) := by
          rw [integral_eq_massAddOne_mul_cemeteryIntegral]

/-- The cemetery embedding induces the finite-measure weak topology
because the mass coordinate together with the cemetery probability coordinate is equivalent to the
full family of bounded-continuous test integrals. -/
private theorem finiteMeasureCemeteryEmbedding_inducing :
    IsInducing
      (finiteMeasureCemeteryEmbedding :
        MeasureTheory.FiniteMeasure E →
          NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) := by
  let emb : MeasureTheory.FiniteMeasure E →
      NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) :=
    finiteMeasureCemeteryEmbedding
  have hProbability :
      Continuous (fun μ : MeasureTheory.FiniteMeasure E ↦
        finiteMeasureCemeteryProbability μ) := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro g
    -- Proof comment: the cemetery probability integral is an explicit continuous expression in
    -- the mass and the original finite-measure integral.
    have hMassInv :
        Continuous (fun μ : MeasureTheory.FiniteMeasure E ↦
          (((μ.mass : ℝ) + 1)⁻¹)) := by
      refine ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).add continuous_const).inv₀
        ?_
      intro μ
      have hmassNonneg : 0 ≤ (μ.mass : ℝ) := by exact_mod_cast μ.mass.2
      have hmassPos : 0 < ((μ.mass : ℝ) + 1) := by linarith
      exact hmassPos.ne'
    have hIntegral :
        Continuous (fun μ : MeasureTheory.FiniteMeasure E ↦
          ∫ x, inlRestrictedTest g x ∂((μ : Measure E))) :=
      FiniteMeasure.continuous_integral_boundedContinuousFunction (inlRestrictedTest g)
    simp only [integral_finiteMeasureCemeteryProbability, Function.comp_apply]
    exact hMassInv.mul (hIntegral.add continuous_const)
  have hEmbeddingContinuous : Continuous emb := by
    -- Proof comment: the mass coordinate is already continuous, so continuity reduces to the
    -- probability coordinate handled above.
    exact FiniteMeasure.continuous_mass.prodMk hProbability
  rw [Topology.isInducing_iff_nhds]
  intro μ
  refine le_antisymm (hEmbeddingContinuous.continuousAt : ContinuousAt emb μ).le_comap ?_
  -- Proof comment: if a net of cemetery coordinates converges, then every bounded-continuous
  -- finite-measure integral converges by the explicit recovery formula, so the finite measures
  -- converge in their owner weak topology.
  change Tendsto (fun ν : MeasureTheory.FiniteMeasure E ↦ ν) (Filter.comap emb (𝓝 (emb μ)))
    (𝓝 μ)
  exact FiniteMeasure.tendsto_of_forall_integral_tendsto <| by
      intro f
      let recoveredIntegral :
          NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) → ℝ :=
        fun y ↦ (((y.1 : ℝ) + 1)) *
          ∫ z, cemeteryExtendedTest f z ∂((y.2 : Measure (E ⊕ Unit)))
      have hRecoveredIntegral : Continuous recoveredIntegral := by
        have hMass :
            Continuous (fun y : NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) ↦
              ((y.1 : ℝ) + 1)) :=
          (NNReal.continuous_coe.comp continuous_fst).add continuous_const
        have hIntegral :
            Continuous (fun y : NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) ↦
              ∫ z, cemeteryExtendedTest f z ∂((y.2 : Measure (E ⊕ Unit)))) :=
          (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
            (cemeteryExtendedTest f)).comp continuous_snd
        exact hMass.mul hIntegral
      have hFactor :
          (fun ν : MeasureTheory.FiniteMeasure E ↦ ∫ x, f x ∂((ν : Measure E))) =
            recoveredIntegral ∘ emb := by
        funext ν
        exact integral_eq_massAddOne_mul_cemeteryIntegral f ν
      rw [hFactor]
      have hValue :
          recoveredIntegral (emb μ) = ∫ x, f x ∂((μ : Measure E)) := by
        exact (integral_eq_massAddOne_mul_cemeteryIntegral f μ).symm
      simpa [hValue] using
        (hRecoveredIntegral.continuousAt : ContinuousAt recoveredIntegral (emb μ)).tendsto.comp
          Filter.tendsto_comap

/-- The cemetery embedding is a topological embedding. -/
private theorem finiteMeasureCemeteryEmbedding_isEmbedding
    [TopologicalSpace.SeparableSpace E] :
    IsEmbedding
      (finiteMeasureCemeteryEmbedding :
        MeasureTheory.FiniteMeasure E →
          NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) := by
  -- Proof comment: after separating the owner-facing topology bookkeeping from the integral
  -- recovery argument, the embedding theorem is immediate.
  exact ⟨finiteMeasureCemeteryEmbedding_inducing, finiteMeasureCemeteryEmbedding_injective⟩

/-- Recovering a finite measure from cemetery coordinates rescales the
`Sum.inl` restriction of the probability coordinate by the mass parameter plus one. -/
private def finiteMeasureCemeteryRecovery
    (y : NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) :
    MeasureTheory.FiniteMeasure E :=
  (y.1 + 1) • (y.2.toFiniteMeasure.comap Sum.inl)

/-- The recovered finite measure integrates a bounded continuous test
function by the same explicit cemetery formula used in the forward embedding. -/
private theorem integral_finiteMeasureCemeteryRecovery
    (f : E →ᵇ ℝ) (y : NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) :
    ∫ x, f x ∂((finiteMeasureCemeteryRecovery y : Measure E)) =
      (((y.1 : ℝ) + 1)) *
        ∫ z, cemeteryExtendedTest f z ∂((y.2 : Measure (E ⊕ Unit))) := by
  let ν : MeasureTheory.FiniteMeasure E := y.2.toFiniteMeasure.comap Sum.inl
  have hMap :
      Measure.map (Sum.inl : E → E ⊕ Unit) (ν : Measure E) =
        Measure.restrict (y.2 : Measure (E ⊕ Unit)) (Set.range (Sum.inl : E → E ⊕ Unit)) := by
    -- Proof comment: pushing the `Sum.inl` comap back forward identifies it with restriction to
    -- the `Sum.inl` copy of `E`.
    simpa [ν] using
      (MeasurableEmbedding.map_comap measurableEmbedding_sumInl (y.2 : Measure (E ⊕ Unit)))
  have hRestrict :
      ∫ z, cemeteryExtendedTest f z
          ∂(Measure.restrict (y.2 : Measure (E ⊕ Unit)) (Set.range (Sum.inl : E → E ⊕ Unit))) =
        ∫ z, cemeteryExtendedTest f z ∂((y.2 : Measure (E ⊕ Unit))) := by
    -- Proof comment: the cemetery extension vanishes on the complement `{Sum.inr ()}`, so
    -- restricting to the `Sum.inl` range does not change the integral.
    rw [← integral_indicator measurableEmbedding_sumInl.measurableSet_range]
    refine integral_congr_ae <| Filter.Eventually.of_forall fun z ↦ ?_
    rcases z with z | u
    · simp [measurableEmbedding_sumInl.measurableSet_range]
    · simp [measurableEmbedding_sumInl.measurableSet_range, cemeteryExtendedTest]
  -- Proof comment: map the comap measure back to the `Sum.inl` copy, then remove the redundant
  -- range restriction because the test extension is already zero at the cemetery point.
  calc
    ∫ x, f x ∂((finiteMeasureCemeteryRecovery y : Measure E))
      = (((y.1 : ℝ) + 1)) * ∫ x, f x ∂((ν : Measure E)) := by
          change
            ∫ x, f x ∂((y.1 + 1 : NNReal) • (ν : Measure E)) =
              (((y.1 : ℝ) + 1)) * ∫ x, f x ∂((ν : Measure E))
          rw [integral_smul_nnreal_measure]
          change (↑(y.1 + 1 : NNReal) : ℝ) * (∫ x, f x ∂(ν : Measure E)) = _
          rw [NNReal.coe_add, NNReal.coe_one]
    _ = (((y.1 : ℝ) + 1)) *
          ∫ x, (cemeteryExtendedTest f) (Sum.inl x) ∂((ν : Measure E)) := by
          refine congrArg (fun t : ℝ ↦ (((y.1 : ℝ) + 1)) * t) ?_
          refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
          simp [cemeteryExtendedTest]
    _ = (((y.1 : ℝ) + 1)) *
          ∫ z, cemeteryExtendedTest f z ∂(Measure.map (Sum.inl : E → E ⊕ Unit) (ν : Measure E)) := by
          rw [integral_map_sumInl_boundedContinuous (cemeteryExtendedTest f) ν]
    _ = (((y.1 : ℝ) + 1)) *
          ∫ z, cemeteryExtendedTest f z
            ∂(Measure.restrict (y.2 : Measure (E ⊕ Unit))
              (Set.range (Sum.inl : E → E ⊕ Unit))) := by
          rw [hMap]
    _ = (((y.1 : ℝ) + 1)) *
          ∫ z, cemeteryExtendedTest f z ∂((y.2 : Measure (E ⊕ Unit))) := by
          rw [hRestrict]

/-- The probability coordinate of the cemetery embedding is continuous. -/
private theorem continuous_finiteMeasureCemeteryProbability :
    Continuous (fun μ : MeasureTheory.FiniteMeasure E ↦ finiteMeasureCemeteryProbability μ) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  -- Proof comment: the cemetery integral is an explicit continuous expression in the total mass
  -- and the original bounded-continuous integral.
  have hMassInv :
      Continuous (fun μ : MeasureTheory.FiniteMeasure E ↦ (((μ.mass : ℝ) + 1)⁻¹)) := by
    refine ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).add continuous_const).inv₀
      ?_
    intro μ
    have hmassPos : 0 < ((μ.mass : ℝ) + 1) := by positivity
    exact hmassPos.ne'
  have hIntegral :
      Continuous (fun μ : MeasureTheory.FiniteMeasure E ↦
        ∫ x, inlRestrictedTest g x ∂((μ : Measure E))) :=
    FiniteMeasure.continuous_integral_boundedContinuousFunction (inlRestrictedTest g)
  simp only [integral_finiteMeasureCemeteryProbability, Function.comp_apply]
  exact hMassInv.mul (hIntegral.add continuous_const)

/-- The cemetery recovery map is continuous because bounded-continuous
integrals factor through the two ambient coordinates by an explicit formula. -/
private theorem continuous_finiteMeasureCemeteryRecovery :
    Continuous
      (finiteMeasureCemeteryRecovery :
        NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) →
          MeasureTheory.FiniteMeasure E) := by
  rw [FiniteMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hEq :
      (fun y : NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) ↦
        ∫ x, f x ∂((finiteMeasureCemeteryRecovery y : Measure E))) =
        fun y : NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) ↦
          (((y.1 : ℝ) + 1)) *
            ∫ z, cemeteryExtendedTest f z ∂((y.2 : Measure (E ⊕ Unit))) := by
    funext y
    exact integral_finiteMeasureCemeteryRecovery f y
  -- Proof comment: once the integral is rewritten through the explicit recovery formula, both
  -- factors are continuous in the ambient product coordinates.
  rw [hEq]
  have hMass :
      Continuous (fun y : NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) ↦
        ((y.1 : ℝ) + 1)) :=
    (NNReal.continuous_coe.comp continuous_fst).add continuous_const
  have hIntegral :
      Continuous (fun y : NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) ↦
        ∫ z, cemeteryExtendedTest f z ∂((y.2 : Measure (E ⊕ Unit)))) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (cemeteryExtendedTest f)).comp continuous_snd
  exact hMass.mul hIntegral

/-- The cemetery recovery map is a genuine inverse to the forward
embedding on finite measures. -/
private theorem finiteMeasureCemeteryRecovery_leftInverse :
    Function.LeftInverse
      (finiteMeasureCemeteryRecovery :
        NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) →
          MeasureTheory.FiniteMeasure E)
      (finiteMeasureCemeteryEmbedding :
        MeasureTheory.FiniteMeasure E →
          NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) := by
  intro μ
  -- Proof comment: both the forward and backward formulas recover the same bounded-continuous
  -- integrals, so the finite measures coincide.
  refine FiniteMeasure.ext_of_forall_integral_eq ?_
  intro f
  calc
    ∫ x, f x ∂((finiteMeasureCemeteryRecovery (finiteMeasureCemeteryEmbedding μ) : Measure E))
      = (((μ.mass : ℝ) + 1)) *
          ∫ z, cemeteryExtendedTest f z
            ∂(finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) := by
              simpa [finiteMeasureCemeteryEmbedding] using
                integral_finiteMeasureCemeteryRecovery f (finiteMeasureCemeteryEmbedding μ)
    _ = ∫ x, f x ∂((μ : Measure E)) := by
          rw [← integral_eq_massAddOne_mul_cemeteryIntegral]

/-- The cemetery embedding has closed range because the explicit
recovery map is continuous on the whole ambient product. -/
private theorem finiteMeasureCemeteryEmbedding_isClosedEmbedding :
    IsClosedEmbedding
      (finiteMeasureCemeteryEmbedding :
        MeasureTheory.FiniteMeasure E →
          NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) := by
  let emb : MeasureTheory.FiniteMeasure E →
      NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit) :=
    finiteMeasureCemeteryEmbedding
  -- Proof comment: a continuous left inverse upgrades the already explicit cemetery embedding to
  -- a closed embedding.
  exact finiteMeasureCemeteryRecovery_leftInverse.isClosedEmbedding
    continuous_finiteMeasureCemeteryRecovery
    (FiniteMeasure.continuous_mass.prodMk continuous_finiteMeasureCemeteryProbability)

/-- On a compact Polish space, the weak topology on finite measures is
Polish because the cemetery embedding lands in a compact-metrizable ambient probability space. -/
private theorem finiteMeasure_weakTopology_polish_of_compact
    [CompactSpace E] [PolishSpace E] :
    PolishSpace (MeasureTheory.FiniteMeasure E) := by
  -- Local instance justification (proof-local temporary data): the compact-base result supplies Polishness of the probability factor in this closed embedding.
  letI : PolishSpace (MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) := probabilityMeasure_polish_of_compact
  exact finiteMeasureCemeteryEmbedding_isClosedEmbedding.polishSpace

/-- The disjoint sum of locally compact spaces is locally compact. -/
private theorem sumLocallyCompactSpace
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] :
    LocallyCompactSpace (X ⊕ Y) := by
  constructor
  intro z t ht
  cases z with
  | inl x =>
      rw [nhds_inl] at ht
      rcases LocallyCompactSpace.local_compact_nhds x (Sum.inl ⁻¹' t) ht with
        ⟨K, hKnhds, hKt, hKcompact⟩
      refine ⟨Sum.inl '' K, ?_, ?_, hKcompact.image continuous_inl⟩
      · rw [nhds_inl]
        have hpre :
            ((Sum.inl : X → X ⊕ Y) ⁻¹' ((Sum.inl : X → X ⊕ Y) '' K)) = K := by
          ext a
          constructor
          · intro ha
            rcases ha with ⟨b, hb, hba⟩
            cases hba
            simpa using hb
          · intro ha
            exact ⟨a, ha, rfl⟩
        simpa [hpre] using hKnhds
      · intro y hy
        rcases hy with ⟨a, ha, rfl⟩
        exact hKt ha
  | inr y =>
      rw [nhds_inr] at ht
      rcases LocallyCompactSpace.local_compact_nhds y (Sum.inr ⁻¹' t) ht with
        ⟨K, hKnhds, hKt, hKcompact⟩
      refine ⟨Sum.inr '' K, ?_, ?_, hKcompact.image continuous_inr⟩
      · rw [nhds_inr]
        have hpre :
            ((Sum.inr : Y → X ⊕ Y) ⁻¹' ((Sum.inr : Y → X ⊕ Y) '' K)) = K := by
          ext a
          constructor
          · intro ha
            rcases ha with ⟨b, hb, hba⟩
            cases hba
            simpa using hb
          · intro ha
            exact ⟨a, ha, rfl⟩
        simpa [hpre] using hKnhds
      · intro y' hy'
        rcases hy' with ⟨a, ha, rfl⟩
        exact hKt ha

/-- Pushing forward a probability measure along `X ↪ OnePoint X`
preserves the mass of image sets. -/
private def probabilityMeasureMapCoe
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    (P : MeasureTheory.ProbabilityMeasure X) :
    MeasureTheory.ProbabilityMeasure (OnePoint X) :=
  let hf : MeasurableEmbedding ((↑) : X → OnePoint X) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  MeasureTheory.ProbabilityMeasure.mapAEMeasurable P hf.measurable.aemeasurable

/-- Pushing forward a probability measure along `X ↪ OnePoint X`
preserves the mass of image sets. -/
private theorem probabilityMeasure_toMeasure_map_coe_apply_image
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    (P : MeasureTheory.ProbabilityMeasure X) {s : Set X} (hs : MeasurableSet s) :
    ((probabilityMeasureMapCoe P : MeasureTheory.ProbabilityMeasure (OnePoint X)) :
        Measure (OnePoint X))
      (((↑) : X → OnePoint X) '' s) = (P : Measure X) s := by
  let hf : MeasurableEmbedding ((↑) : X → OnePoint X) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  -- Proof comment: evaluate the pushforward on an image set and collapse the preimage of that
  -- image along the injective one-point embedding.
  change
    ((MeasureTheory.ProbabilityMeasure.mapAEMeasurable P hf.measurable.aemeasurable :
        MeasureTheory.ProbabilityMeasure (OnePoint X)) : Measure (OnePoint X))
      (((↑) : X → OnePoint X) '' s) = (P : Measure X) s
  rw [MeasureTheory.ProbabilityMeasure.map_apply' _ hf.measurable.aemeasurable
    (hf.measurableSet_image' hs)]
  rw [OnePoint.coe_injective.preimage_image]

/-- If a probability measure on `OnePoint X` gives full mass to the
embedded copy of `X`, then mapping back the comap along `X ↪ OnePoint X` recovers the original
measure. -/
private theorem measure_map_comap_coe_eq_self_of_fullMass
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    {Q : MeasureTheory.ProbabilityMeasure (OnePoint X)}
    (hQ : Q (Set.range ((↑) : X → OnePoint X)) = 1) :
    Measure.map ((↑) : X → OnePoint X) ((Q : Measure (OnePoint X)).comap ((↑) : X → OnePoint X)) =
      (Q : Measure (OnePoint X)) := by
  let hf : MeasurableEmbedding ((↑) : X → OnePoint X) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hQae : Set.range ((↑) : X → OnePoint X) ∈ ae (Q : Measure (OnePoint X)) := by
    -- Proof comment: full mass on the embedded copy of `X` means the point at infinity is null.
    refine (MeasureTheory.mem_ae_iff_prob_eq_one hf.measurableSet_range).2 ?_
    simpa [MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      (congrArg (fun x : NNReal ↦ (x : ℝ≥0∞)) hQ)
  calc
    Measure.map ((↑) : X → OnePoint X) ((Q : Measure (OnePoint X)).comap ((↑) : X → OnePoint X)) =
        (Q : Measure (OnePoint X)).restrict (Set.range ((↑) : X → OnePoint X)) := by
          simpa using hf.map_comap (Q : Measure (OnePoint X))
    _ = (Q : Measure (OnePoint X)) := Measure.restrict_eq_self_of_ae_mem hQae

/-- If probability measures on the one-point compactification converge
weakly to a limit that still gives full mass to the original space, then the pulled-back
probability measures on the original space converge weakly as well. -/
private theorem tendsto_probabilityMeasure_of_tendsto_onePoint
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    [HasOuterApproxClosed (OnePoint X)]
    {Ps : ℕ → MeasureTheory.ProbabilityMeasure X}
    {Q : MeasureTheory.ProbabilityMeasure (OnePoint X)}
    (hQ : Q (Set.range ((↑) : X → OnePoint X)) = 1)
    (h :
      Tendsto
        (fun n ↦ probabilityMeasureMapCoe (Ps n))
        atTop
        (𝓝 Q)) :
    ∃ P : MeasureTheory.ProbabilityMeasure X,
      Tendsto Ps atTop (𝓝 P) ∧
        probabilityMeasureMapCoe P = Q := by
  let hf : MeasurableEmbedding ((↑) : X → OnePoint X) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hQae : Set.range ((↑) : X → OnePoint X) ∈ ae (Q : Measure (OnePoint X)) := by
    -- Proof comment: the limit measure charges only the embedded copy of `X`, so its comap is
    -- again a probability measure.
    refine (MeasureTheory.mem_ae_iff_prob_eq_one hf.measurableSet_range).2 ?_
    simpa [MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      (congrArg (fun x : NNReal ↦ (x : ℝ≥0∞)) hQ)
  let P : MeasureTheory.ProbabilityMeasure X :=
    ⟨(Q : Measure (OnePoint X)).comap ((↑) : X → OnePoint X),
      hf.isProbabilityMeasure_comap hQae⟩
  have hmapMeasure :
      Measure.map ((↑) : X → OnePoint X) (P : Measure X) = (Q : Measure (OnePoint X)) := by
    -- Proof comment: map-comap becomes an exact inverse after removing the null point at
    -- infinity.
    simpa [P] using measure_map_comap_coe_eq_self_of_fullMass hQ
  have hmapP :
      probabilityMeasureMapCoe P = Q := by
    -- Proof comment: upgrade the measure-level recovery statement to an equality of probability
    -- measures by comparing their values on measurable sets.
    apply MeasureTheory.ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
    intro s hs
    have hs' := congrArg (fun μ : Measure (OnePoint X) ↦ μ s) hmapMeasure
    exact hs'
  have hOpen :
      ∀ G, IsOpen G →
        (P : Measure X) G ≤ atTop.liminf (fun n ↦ (Ps n : Measure X) G) := by
    intro G hG
    let G' : Set (OnePoint X) := ((↑) : X → OnePoint X) '' G
    have hG' : IsOpen G' := by
      simpa [G'] using (OnePoint.isOpen_image_coe.2 hG)
    have hliminf :
        (Q : Measure (OnePoint X)) G' ≤
          atTop.liminf
            (fun n ↦
              ((probabilityMeasureMapCoe (Ps n) :
                  MeasureTheory.ProbabilityMeasure (OnePoint X)) :
                Measure (OnePoint X)) G') := by
      exact MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG'
    have hleft : (P : Measure X) G = (Q : Measure (OnePoint X)) G' := by
      simpa [P, G'] using (hf.comap_apply (Q : Measure (OnePoint X)) G)
    have hright :
        (fun n ↦
            ((probabilityMeasureMapCoe (Ps n) :
                MeasureTheory.ProbabilityMeasure (OnePoint X)) :
              Measure (OnePoint X)) G') =
          fun n ↦ (Ps n : Measure X) G := by
      funext n
      simpa [G'] using
        probabilityMeasure_toMeasure_map_coe_apply_image (Ps n) hG.measurableSet
    rw [← hleft, hright] at hliminf
    exact hliminf
  refine ⟨P, ?_, hmapP⟩
  -- Proof comment: the Portmanteau open-set criterion transports the convergence back from
  -- `OnePoint X` to `X`.
  exact MeasureTheory.tendsto_of_forall_isOpen_le_liminf_nat' hOpen

/-- Pushing a probability measure forward along `X ↪ OnePoint X`
assigns zero mass to the point at infinity. -/
private theorem probabilityMeasure_map_coe_apply_infty_eq_zero
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    (P : MeasureTheory.ProbabilityMeasure X) :
    ((probabilityMeasureMapCoe P : MeasureTheory.ProbabilityMeasure (OnePoint X)) :
        Measure (OnePoint X))
      {OnePoint.infty} = 0 := by
  let hf : MeasurableEmbedding ((↑) : X → OnePoint X) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  -- Proof comment: the preimage of `∞` under the canonical embedding is empty.
  rw [probabilityMeasureMapCoe, MeasureTheory.ProbabilityMeasure.map_apply' P
    hf.measurable.aemeasurable OnePoint.isClosed_infty.measurableSet]
  simpa [OnePoint.coe_preimage_infty]

/-- The zero-mass-at-`∞` locus inside
`ProbabilityMeasure (OnePoint X)`. -/
private abbrev zeroMassAtInftySubtype
    (X : Type u) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)] :=
  {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) //
    ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0}

/-- The embedded copy of `X` has full mass exactly when the mass at
`∞` vanishes. -/
private theorem probabilityMeasure_fullMass_range_of_infty_eq_zero
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    {Q : MeasureTheory.ProbabilityMeasure (OnePoint X)}
    (hQ : ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0) :
    Q (Set.range ((↑) : X → OnePoint X)) = 1 := by
  have hRangeMeasure :
      ((Q : Measure (OnePoint X)) (Set.range ((↑) : X → OnePoint X))) =
        ((Q : Measure (OnePoint X)) Set.univ) := by
    -- Proof comment: the complement of the embedded copy of `X` is exactly `{∞}`, so the null
    -- cemetery mass forces the range to carry the whole probability mass.
    apply MeasureTheory.measure_of_measure_compl_eq_zero
    simpa [OnePoint.compl_range_coe] using hQ
  -- Proof comment: the probability mass splits between the open copy of `X` and the cemetery
  -- point, so vanishing cemetery mass forces full mass on the range of `X`.
  have hRangeMeasure' :
      ((Q : Measure (OnePoint X)) (Set.range ((↑) : X → OnePoint X))) = 1 := by
    simpa using hRangeMeasure
  exact ENNReal.coe_inj.mp <| by
    simpa [MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hRangeMeasure'

/-- Vanishing cemetery mass implies that the embedded copy of `X` is an
almost-everywhere event. -/
private theorem probabilityMeasure_range_ae_of_infty_eq_zero
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    {Q : MeasureTheory.ProbabilityMeasure (OnePoint X)}
    (hQ : ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0) :
    Set.range ((↑) : X → OnePoint X) ∈ ae (Q : Measure (OnePoint X)) := by
  have hRange : Q (Set.range ((↑) : X → OnePoint X)) = 1 :=
    probabilityMeasure_fullMass_range_of_infty_eq_zero hQ
  -- Proof comment: the owner lemma `mem_ae_iff_prob_eq_one` turns the full-mass statement into
  -- the exact `ae` condition needed by the comap probability-measure constructor.
  refine (MeasureTheory.mem_ae_iff_prob_eq_one
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_range).2 ?_
  simpa [MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
    (congrArg (fun x : NNReal ↦ (x : ℝ≥0∞)) hRange)

/-- The one-point pushforward of probability measures is injective. -/
private theorem probabilityMeasureMapCoe_injective
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)] :
    Function.Injective
      (probabilityMeasureMapCoe :
        MeasureTheory.ProbabilityMeasure X →
          MeasureTheory.ProbabilityMeasure (OnePoint X)) := by
  intro P₁ P₂ hP
  apply MeasureTheory.ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro s hs
  -- Proof comment: equality of the pushforwards identifies the masses of all image measurable
  -- sets, and those image masses recover the original measures.
  simpa [probabilityMeasure_toMeasure_map_coe_apply_image P₁ hs,
    probabilityMeasure_toMeasure_map_coe_apply_image P₂ hs] using
    congrArg
      (fun Q : MeasureTheory.ProbabilityMeasure (OnePoint X) ↦
        ((Q : Measure (OnePoint X)) (((↑) : X → OnePoint X) '' s)))
      hP

/-- Recover a probability measure on `X` from a one-point measure with
zero mass at `∞` by comapping along `X ↪ OnePoint X`. -/
private def probabilityMeasureRecoverFromOnePoint
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)] :
    zeroMassAtInftySubtype X → MeasureTheory.ProbabilityMeasure X :=
  fun Q ↦
    let hf : MeasurableEmbedding ((↑) : X → OnePoint X) :=
      OnePoint.isOpenEmbedding_coe.measurableEmbedding
    ⟨(Q.1 : Measure (OnePoint X)).comap ((↑) : X → OnePoint X),
      hf.isProbabilityMeasure_comap (probabilityMeasure_range_ae_of_infty_eq_zero Q.2)⟩

/-- The comap recovery map is an actual inverse to the one-point
pushforward on the zero-mass subtype. -/
private theorem probabilityMeasureRecoverFromOnePoint_leftInverse
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)] :
    ∀ Q : zeroMassAtInftySubtype X,
      probabilityMeasureMapCoe (probabilityMeasureRecoverFromOnePoint Q) = Q.1 := by
  intro Q
  have hmapMeasure :
      Measure.map ((↑) : X → OnePoint X)
        ((probabilityMeasureRecoverFromOnePoint Q : MeasureTheory.ProbabilityMeasure X) :
          Measure X) =
        (Q.1 : Measure (OnePoint X)) := by
    -- Proof comment: map-comap is exact because the recovered measure lives entirely on the
    -- embedded copy of `X`.
    exact measure_map_comap_coe_eq_self_of_fullMass
      (probabilityMeasure_fullMass_range_of_infty_eq_zero Q.2)
  apply MeasureTheory.ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro s hs
  exact congrArg (fun μ : Measure (OnePoint X) ↦ μ s) hmapMeasure

/-- The forward one-point pushforward already lands in the zero-mass
subtype. -/
private def probabilityMeasureMapCoe_zeroMass
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)] :
    MeasureTheory.ProbabilityMeasure X → zeroMassAtInftySubtype X :=
  fun P ↦ ⟨probabilityMeasureMapCoe P, probabilityMeasure_map_coe_apply_infty_eq_zero P⟩

/-- Recovering from the zero-mass one-point model really inverts the
forward embedding on `ProbabilityMeasure X`. -/
private theorem probabilityMeasureRecoverFromOnePoint_rightInverse
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    (P : MeasureTheory.ProbabilityMeasure X) :
    probabilityMeasureRecoverFromOnePoint (probabilityMeasureMapCoe_zeroMass P) = P := by
  -- Proof comment: the forward map of the recovered probability measure coincides with the
  -- original one-point pushforward, so injectivity of the forward map identifies the source
  -- probability measures.
  apply probabilityMeasureMapCoe_injective
  simpa [probabilityMeasureMapCoe_zeroMass] using
    probabilityMeasureRecoverFromOnePoint_leftInverse
      (Q := probabilityMeasureMapCoe_zeroMass P)

/-- The forward map into the zero-mass one-point model is continuous. -/
private theorem continuous_probabilityMeasureMapCoe_zeroMass
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [OpensMeasurableSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    [OpensMeasurableSpace (OnePoint X)] :
    Continuous
      (probabilityMeasureMapCoe_zeroMass :
        MeasureTheory.ProbabilityMeasure X → zeroMassAtInftySubtype X) := by
  -- Proof comment: continuity into the subtype is just continuity of the ambient one-point
  -- pushforward map, together with the already proved zero-mass side condition.
  change Continuous fun P : MeasureTheory.ProbabilityMeasure X ↦
    (⟨probabilityMeasureMapCoe P, probabilityMeasure_map_coe_apply_infty_eq_zero P⟩ :
      zeroMassAtInftySubtype X)
  exact
    (MeasureTheory.ProbabilityMeasure.continuous_map (Ω := X) (Ω' := OnePoint X)
      OnePoint.continuous_coe).subtype_mk
      (fun P ↦ probabilityMeasure_map_coe_apply_infty_eq_zero P)

/-- The one-point compactification of a locally compact Polish space is
again Polish. -/
private theorem onePoint_polish
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X] :
    PolishSpace (OnePoint X) := by
  -- Local instance justification (defeq pin): the compactification needs a compatible metric to apply compact metric completeness with its given topology.
  letI : MetricSpace (OnePoint X) := TopologicalSpace.metrizableSpaceMetric _
  -- Proof comment: compactness plus the metrizable structure obtained from Urysohn's theorem
  -- upgrades the one-point compactification to a Polish space.
  infer_instance

/-- The zero-mass one-point recovery map is continuous. -/
private theorem continuous_probabilityMeasureRecoverFromOnePoint
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [OpensMeasurableSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    [OpensMeasurableSpace (OnePoint X)]
    [LocallyCompactSpace X] [PolishSpace X] :
    Continuous
      (probabilityMeasureRecoverFromOnePoint :
        zeroMassAtInftySubtype X → MeasureTheory.ProbabilityMeasure X) := by
  -- Local instance justification (proof-local temporary data): the compactification Polish result supplies the topological hypotheses for weak probability convergence here.
  letI : PolishSpace (OnePoint X) := onePoint_polish
  change Continuous
    (probabilityMeasureRecoverFromOnePoint :
      {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) //
          ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0} →
        MeasureTheory.ProbabilityMeasure X)
  let rawRecover :
      {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) //
          ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0} →
        MeasureTheory.ProbabilityMeasure X :=
    probabilityMeasureRecoverFromOnePoint
  -- Local instance justification (proof-local temporary data): the raw subtype inherits a metrizable topology through its embedding, enabling the sequential continuity criterion.
  letI :
      TopologicalSpace.MetrizableSpace
        {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) //
          ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0} :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  refine (continuous_iff_seqContinuous :
    Continuous rawRecover ↔ SeqContinuous rawRecover).2 ?_
  intro Qs Q hQs
  have hQsTop :
      Tendsto (fun n ↦ (Qs n).1) atTop (𝓝 Q.1) := by
    exact (continuous_subtype_val.tendsto Q).comp hQs
  have hMapSeq :
      (fun n ↦
          probabilityMeasureMapCoe
            (probabilityMeasureRecoverFromOnePoint (Qs n))) =
        fun n ↦ (Qs n).1 := by
    funext n
    exact probabilityMeasureRecoverFromOnePoint_leftInverse (Q := Qs n)
  obtain ⟨P, hP, hMapP⟩ :=
    tendsto_probabilityMeasure_of_tendsto_onePoint
      (Ps := fun n ↦ probabilityMeasureRecoverFromOnePoint (Qs n))
      (Q := Q.1)
      (probabilityMeasure_fullMass_range_of_infty_eq_zero Q.2) <| by
        simpa [hMapSeq] using hQsTop
  have hRecoverMap :
      probabilityMeasureMapCoe (probabilityMeasureRecoverFromOnePoint Q) = Q.1 :=
    probabilityMeasureRecoverFromOnePoint_leftInverse (Q := Q)
  have hP_eq : P = probabilityMeasureRecoverFromOnePoint Q := by
    apply probabilityMeasureMapCoe_injective
    rw [hMapP, hRecoverMap]
  -- Proof comment: the transported limit is uniquely determined because the one-point pushforward
  -- is injective on probability measures.
  rw [hP_eq] at hP
  exact hP

/-- The one-point model gives a closed embedding into the zero-mass
subtype. -/
private theorem probabilityMeasureMapCoe_zeroMass_isClosedEmbedding
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [OpensMeasurableSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    [OpensMeasurableSpace (OnePoint X)]
    [LocallyCompactSpace X] [PolishSpace X] :
    IsClosedEmbedding
      (probabilityMeasureMapCoe_zeroMass :
        MeasureTheory.ProbabilityMeasure X → zeroMassAtInftySubtype X) := by
  change IsClosedEmbedding
    (fun P : MeasureTheory.ProbabilityMeasure X ↦
      (⟨probabilityMeasureMapCoe P, probabilityMeasure_map_coe_apply_infty_eq_zero P⟩ :
        {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) //
          ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0}))
  let rawForward :
      MeasureTheory.ProbabilityMeasure X →
        {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) //
          ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0} :=
    fun P ↦ ⟨probabilityMeasureMapCoe P, probabilityMeasure_map_coe_apply_infty_eq_zero P⟩
  let rawRecover :
      {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) //
          ((Q : Measure (OnePoint X)) {OnePoint.infty}) = 0} →
        MeasureTheory.ProbabilityMeasure X :=
    probabilityMeasureRecoverFromOnePoint
  -- Local instance justification (proof-local temporary data): the compactification Polish result supplies the topological hypotheses for weak probability convergence here.
  letI : PolishSpace (OnePoint X) := onePoint_polish
  -- Proof comment: once both directions are continuous, the explicit inverse package upgrades the
  -- one-point model from a set-theoretic identification to a closed embedding.
  exact Function.LeftInverse.isClosedEmbedding
    (f := rawRecover)
    (g := rawForward)
    (h := fun P ↦ probabilityMeasureRecoverFromOnePoint_rightInverse (P := P))
    (show Continuous rawRecover from continuous_probabilityMeasureRecoverFromOnePoint)
    (show Continuous rawForward from continuous_probabilityMeasureMapCoe_zeroMass)

/-- The strict sublevel sets of the cemetery mass are open in the
one-point probability space. -/
private theorem probabilityMeasure_inftyMass_lt_isOpen
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    [OpensMeasurableSpace (OnePoint X)]
    [LocallyCompactSpace X] [PolishSpace X] {r : ℝ≥0∞} (hr : 0 < r) :
    IsOpen {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) |
      ((Q : Measure (OnePoint X)) {OnePoint.infty}) < r} := by
  -- Local instance justification (proof-local temporary data): the compactification Polish result supplies the topological hypotheses for weak probability convergence here.
  letI : PolishSpace (OnePoint X) := onePoint_polish
  let s : Set (MeasureTheory.ProbabilityMeasure (OnePoint X)) :=
    {Q | r ≤ ((Q : Measure (OnePoint X)) {OnePoint.infty})}
  have hsSeqClosed : IsSeqClosed s := by
    intro Qs Q hQs_mem hQs
    have hr_le_limsup :
        r ≤ atTop.limsup
          (fun n ↦ ((Qs n : Measure (OnePoint X)) {OnePoint.infty})) := by
      exact le_limsup_of_frequently_le <|
        (Filter.Eventually.of_forall hQs_mem).frequently
    -- Proof comment: closed-set Portmanteau makes the `∞`-mass upper semicontinuous, so a
    -- sequence staying above the level `r` cannot drop below `r` in the limit.
    exact hr_le_limsup.trans <|
      MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        (μs := Qs) (μ := Q) hQs OnePoint.isClosed_infty
  have hsClosed : IsClosed s := hsSeqClosed.isClosed
  -- Proof comment: the desired strict sublevel is the complement of the sequentially closed
  -- superlevel set.
  have hEq :
      {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) |
          ((Q : Measure (OnePoint X)) {OnePoint.infty}) < r} = sᶜ := by
    ext Q
    change ((Q : Measure (OnePoint X)) {OnePoint.infty}) < r ↔
      ¬ r ≤ ((Q : Measure (OnePoint X)) {OnePoint.infty})
    exact lt_iff_not_ge
  rw [hEq]
  exact hsClosed.isOpen_compl

/-- An `ℝ≥0∞` quantity is zero if it is strictly smaller than every
reciprocal `1 / (n + 1)`. -/
private theorem ennreal_eq_zero_of_forall_lt_inv_nat_succ {a : ℝ≥0∞}
    (ha : ∀ n : ℕ, a < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) : a = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
  cases n with
  | zero =>
      simpa using hn
  | succ k =>
      exact (not_le_of_gt hn) (ha k).le

/-- The zero-mass-at-`∞` subtype is Polish via a closed compatibility
model inside a countable product of open sublevels. -/
private theorem zeroMassAtInftySubtype_polish
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    [OpensMeasurableSpace (OnePoint X)]
    [LocallyCompactSpace X] [PolishSpace X] :
    PolishSpace (zeroMassAtInftySubtype X) := by
  -- Local instance justification (proof-local temporary data): the compactification Polish result supplies the topological hypotheses for weak probability convergence here.
  letI : PolishSpace (OnePoint X) := onePoint_polish
  -- Local instance justification (proof-local temporary data): the compact-base result supplies Polishness of the ambient probability space used to form the countable product of open sublevels.
  letI : PolishSpace (MeasureTheory.ProbabilityMeasure (OnePoint X)) := probabilityMeasure_polish_of_compact
  let U : ℕ → Set (MeasureTheory.ProbabilityMeasure (OnePoint X)) := fun n ↦
    {Q | ((Q : Measure (OnePoint X)) {OnePoint.infty}) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹}
  let Y : Type u := (n : ℕ) → {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) // U n Q}
  -- Local instance justification (proof-local temporary data): each open sublevel has its own Polish proof, needed to synthesize the dependent product topology’s Polish structure.
  letI : ∀ n : ℕ, PolishSpace {Q : MeasureTheory.ProbabilityMeasure (OnePoint X) // U n Q} :=
    fun n ↦
      (probabilityMeasure_inftyMass_lt_isOpen (X := X) (r := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        (by simp)).polishSpace
  let C : Set Y := {u | ∀ n, (u n).1 = (u 0).1}
  have hCClosed : IsClosed C := by
    rw [show C = ⋂ n, {u : Y | (u n).1 = (u 0).1} by
      ext u
      simp [C]]
    refine isClosed_iInter ?_
    intro n
    exact isClosed_eq
      (continuous_subtype_val.comp (continuous_apply n))
      (continuous_subtype_val.comp (continuous_apply 0))
  let Z : Type u := {u : Y // C u}
  let toAmbient : zeroMassAtInftySubtype X → Y := fun Q n ↦
    ⟨Q.1, by
      -- Proof comment: zero cemetery mass lies in every strict reciprocal sublevel.
      change ((Q.1 : Measure (OnePoint X)) {OnePoint.infty}) < (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      rw [Q.2]
      simp⟩
  let toFun : zeroMassAtInftySubtype X → Z := fun Q ↦
    ⟨toAmbient Q, by
      intro n
      rfl⟩
  let fromAmbient : Z → MeasureTheory.ProbabilityMeasure (OnePoint X) := fun u ↦ (u.1 0).1
  let fromFun : Z → zeroMassAtInftySubtype X := fun u ↦
    ⟨fromAmbient u, by
      have hlt :
          ∀ n : ℕ,
            ((fromAmbient u : Measure (OnePoint X)) {OnePoint.infty}) <
              ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        intro n
        -- Proof comment: the compatibility equations identify every coordinate with the zeroth
        -- one, so each reciprocal bound applies to the same ambient probability measure.
        have hn := (u.1 n).2
        change (((u.1 n).1 : Measure (OnePoint X)) {OnePoint.infty}) <
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ at hn
        rw [u.2 n] at hn
        exact hn
      exact ennreal_eq_zero_of_forall_lt_inv_nat_succ hlt⟩
  have hToAmbientCont : Continuous toAmbient := by
    refine continuous_pi ?_
    intro n
    exact continuous_subtype_val.subtype_mk (fun Q ↦ by
      change ((Q.1 : Measure (OnePoint X)) {OnePoint.infty}) < (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      rw [Q.2]
      simp)
  have hToCont : Continuous toFun := by
    exact hToAmbientCont.subtype_mk (fun Q ↦ by
      intro n
      rfl)
  have hFromAmbientCont : Continuous fromAmbient := by
    exact continuous_subtype_val.comp
      ((continuous_apply 0).comp continuous_subtype_val)
  have hFromCont : Continuous fromFun := by
    exact hFromAmbientCont.subtype_mk (fun u ↦ by
      have hlt :
          ∀ n : ℕ,
            ((fromAmbient u : Measure (OnePoint X)) {OnePoint.infty}) <
              ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        intro n
        have hn := (u.1 n).2
        change (((u.1 n).1 : Measure (OnePoint X)) {OnePoint.infty}) <
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ at hn
        rw [u.2 n] at hn
        exact hn
      exact ennreal_eq_zero_of_forall_lt_inv_nat_succ hlt)
  let homeo : zeroMassAtInftySubtype X ≃ₜ Z :=
    { toEquiv :=
        { toFun := toFun
          invFun := fromFun
          left_inv := by
            intro Q
            rfl
          right_inv := by
            intro u
            apply Subtype.ext
            funext n
            apply Subtype.ext
            exact (u.2 n).symm }
      continuous_toFun := hToCont
      continuous_invFun := hFromCont }
  -- Proof comment: the closed compatibility locus is Polish, and the explicit constant-family
  -- homeomorphism transfers that structure to the zero-mass subtype.
  exact @Topology.IsClosedEmbedding.polishSpace _ _ _ _ hCClosed.polishSpace _
    homeo.isClosedEmbedding

/-- The weak topology on probability measures over a locally compact Polish Borel space is Polish. -/
instance ProbabilityMeasure.instPolishSpace
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [PolishSpace X] :
    PolishSpace (MeasureTheory.ProbabilityMeasure X) := by
  -- The auxiliary compactification uses its Borel σ-algebra for the pushforward and comap.
  -- Local instance justification (defeq pin): pushforward and comap must share the Borel measurable space on the compactification.
  letI : MeasurableSpace (OnePoint X) := borel (OnePoint X)
  -- Local instance justification (defeq pin): this certifies the exact compactification σ-algebra fixed for the pushforward and comap.
  letI : BorelSpace (OnePoint X) := ⟨rfl⟩
  -- Local instance justification (proof-local temporary data): the compactification Polish result supplies the topological hypotheses for weak probability convergence here.
  letI : PolishSpace (OnePoint X) := onePoint_polish
  let hEmbed :
      IsClosedEmbedding
        (probabilityMeasureMapCoe_zeroMass :
          MeasureTheory.ProbabilityMeasure X → zeroMassAtInftySubtype X) :=
    probabilityMeasureMapCoe_zeroMass_isClosedEmbedding
  -- Proof comment: after replacing the false closed-locus route by the closed compatibility model
  -- for the zero-mass subtype, the existing closed embedding transfers Polishness immediately.
  exact @Topology.IsClosedEmbedding.polishSpace _ _ _ _ zeroMassAtInftySubtype_polish _ hEmbed

/-- The weak topology on finite measures over a separable metric Borel space is metrizable,
as witnessed by the embedding into a mass coordinate and a probability measure. -/
instance FiniteMeasure.instMetrizableSpace
    [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.MetrizableSpace (MeasureTheory.FiniteMeasure E) := by
  -- Route correction: instead of the brittle normalize-at-zero parametrization, embed finite
  -- measures into probabilities on `E ⊕ Unit` by adding a cemetery atom.
  exact
    (show IsEmbedding
        (finiteMeasureCemeteryEmbedding :
          MeasureTheory.FiniteMeasure E →
            NNReal × MeasureTheory.ProbabilityMeasure (E ⊕ Unit)) from
      finiteMeasureCemeteryEmbedding_isEmbedding).metrizableSpace

/-- The weak topology on finite measures over a locally compact Polish metric Borel space
is Polish. -/
instance FiniteMeasure.instPolishSpace
    [LocallyCompactSpace E] [PolishSpace E] :
    PolishSpace (MeasureTheory.FiniteMeasure E) := by
  -- Local instance justification (proof-local temporary data): the local compactness proof of the sum supplies the hypothesis for probability Polishness on the cemetery base.
  letI : LocallyCompactSpace (E ⊕ Unit) := sumLocallyCompactSpace
  -- Proof comment: once the ambient probability-measure factor is Polish, the closed cemetery
  -- embedding transfers Polishness to finite measures.
  exact finiteMeasureCemeteryEmbedding_isClosedEmbedding.polishSpace

/-- In the weak topology on finite measures, assigning zero mass to an
open set is a closed condition. -/
private theorem FiniteMeasure.isClosed_zeroMassOnOpen
    [LocallyCompactSpace E] [PolishSpace E] {U : Set E} (hU : IsOpen U) :
    IsClosed {μ : MeasureTheory.FiniteMeasure E | ((μ : Measure E) U) = 0} := by
  refine (isSeqClosed_iff_isClosed).mp ?_
  intro μs μ hμs hμ
  have hprob :
      Tendsto (fun n ↦ finiteMeasureCemeteryProbability (μs n)) atTop
        (𝓝 (finiteMeasureCemeteryProbability μ)) := by
    exact (continuous_finiteMeasureCemeteryProbability.tendsto _).comp hμ
  have hopenInl : IsOpen (Sum.inl '' U : Set (E ⊕ Unit)) := isOpenMap_inl _ hU
  have hliminf :
      ((finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) (Sum.inl '' U)) ≤
        atTop.liminf (fun n ↦
          (finiteMeasureCemeteryProbability (μs n) : Measure (E ⊕ Unit)) (Sum.inl '' U)) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hprob hopenInl
  have hzeroSeq :
      ∀ n,
        (finiteMeasureCemeteryProbability (μs n) : Measure (E ⊕ Unit)) (Sum.inl '' U) = 0 := by
    intro n
    rw [finiteMeasureCemeteryProbability_apply_inl_image (μ := μs n) hU.measurableSet]
    simpa using hμs n
  have hzeroProb :
      ((finiteMeasureCemeteryProbability μ : Measure (E ⊕ Unit)) (Sum.inl '' U)) = 0 := by
    have hliminfZero :
        atTop.liminf (fun n ↦
          (finiteMeasureCemeteryProbability (μs n) : Measure (E ⊕ Unit)) (Sum.inl '' U)) = 0 := by
      simp [hzeroSeq]
    apply le_antisymm
    · refine le_trans hliminf ?_
      simpa [hliminfZero]
    · exact bot_le
  rw [finiteMeasureCemeteryProbability_apply_inl_image (μ := μ) hU.measurableSet] at hzeroProb
  have hfactor_ne : ((ENNReal.ofNNReal (μ.mass + 1))⁻¹ : ℝ≥0∞) ≠ 0 := by
    simp
  exact (mul_eq_zero.mp hzeroProb).resolve_left hfactor_ne

end Cemetery

namespace FiniteMeasure

-- Compactness of the base gives tightness, and continuity of total mass keeps weak limits
-- in the closed unit sublevel of `NNReal`.
/-- On a compact metric space with its Borel measurable structure, the set of finite measures
of total mass at most one is sequentially compact in the weak topology. -/
theorem isSeqCompact_subprobability
    {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E] :
    IsSeqCompact {μ : FiniteMeasure E | μ.mass ≤ 1} := by
  let F : Set (FiniteMeasure E) := {μ | μ.mass ≤ 1}
  have hF : ∀ μ ∈ F, μ.mass ≤ 1 := by
    -- The defining predicate of `F` supplies the mass bound for subsequence extraction.
    intro μ hμ
    exact hμ
  have hTight : IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' F) := by
    -- Proof comment: on a compact base space every family of measures is tight.
    simpa [F] using
      (IsTightMeasureSet.of_compactSpace :
        IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' F))
  intro μs hμs
  -- Tightness gives a weakly convergent subsequence in the ambient finite-measure space.
  obtain ⟨μ, φ, hφ, hconv⟩ :=
    exists_tendsto_subseq_of_isTightMeasureSet F hF hTight μs <| by
      simpa [F] using hμs
  have hclosed : IsClosed {ν : FiniteMeasure E | ν.mass ≤ 1} := by
    -- Proof comment: the limit remains a subprobability because total mass varies continuously.
    exact isClosed_le FiniteMeasure.continuous_mass continuous_const
  have hμ_mem : μ ∈ {ν : FiniteMeasure E | ν.mass ≤ 1} := by
    have hEventual : ∀ᶠ n in atTop, (μs ∘ φ) n ∈ {ν : FiniteMeasure E | ν.mass ≤ 1} := by
      -- Proof comment: every term of the extracted subsequence stays in the original family.
      exact Eventually.of_forall fun n ↦ by
        simpa using hμs (φ n)
    exact hclosed.mem_of_tendsto hconv hEventual
  exact ⟨μ, hμ_mem, φ, hφ, hconv⟩

section Polish

variable {E : Type u} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

/-- All bounded continuous real-valued tests separate subprobability
finite measures once they are viewed as ambient measures. -/
private theorem allBoundedContinuous_isSeparatingFamilyForSubprobabilities :
    IsSeparatingFamilyFor
        (((↑) : FiniteMeasure E → Measure E) '' {ν : FiniteMeasure E | ν.mass ≤ 1})
        (((↑) : (E →ᵇ ℝ) → E → ℝ) '' (Set.univ : Set (E →ᵇ ℝ))) := by
  unfold IsSeparatingFamilyFor
  constructor
  · intro f hf
    -- Proof comment: membership in the image family means `f` is the underlying function of a
    -- bounded continuous map, hence measurable.
    rcases hf with ⟨g, -, rfl⟩
    exact g.continuous.measurable
  · intro μ ν hμ hν hInt
    -- Proof comment: unwrap the subprobability finite measures behind `μ` and `ν`, then use the
    -- extensionality theorem for finite measures tested on all bounded continuous functions.
    rcases hμ with ⟨μ', hμ', rfl⟩
    rcases hν with ⟨ν', hν', rfl⟩
    exact congrArg ((↑) : FiniteMeasure E → Measure E) <|
      FiniteMeasure.ext_of_forall_integral_eq fun g ↦
        hInt (by exact ⟨g, Set.mem_univ g, rfl⟩) (g.integrable (μ' : Measure E))
          (g.integrable (ν' : Measure E))

/-- A weak limit of subprobability finite measures is again a
subprobability. -/
private theorem limitMass_le_one_of_tendsto_subprobability
    {νs : ℕ → FiniteMeasure E} {ν : FiniteMeasure E}
    (hν : Tendsto νs atTop (𝓝 ν)) (hνs : ∀ n, (νs n).mass ≤ 1) :
    ν.mass ≤ 1 := by
  let S : Set (FiniteMeasure E) := {η : FiniteMeasure E | η.mass ≤ 1}
  have hS_closed : IsClosed S := isClosed_le FiniteMeasure.continuous_mass continuous_const
  have hS_eventually : ∀ᶠ n in atTop, νs n ∈ S := Filter.Eventually.of_forall hνs
  -- Proof comment: the subprobability condition is closed because mass is continuous.
  exact hS_closed.mem_of_tendsto hν hS_eventually

/-- A weak subsequential limit agreeing with `μ` on a separating family
must equal `μ`. -/
private theorem limit_eq_of_tendsto_on_separatingFamily
    {νs : ℕ → FiniteMeasure E} {ν μ : FiniteMeasure E} {𝒞 : Set (E →ᵇ ℝ)}
    (hsep :
      IsSeparatingFamilyFor
        (((↑) : FiniteMeasure E → Measure E) '' {η : FiniteMeasure E | η.mass ≤ 1})
        (((↑) : (E →ᵇ ℝ) → E → ℝ) '' 𝒞))
    (hν : Tendsto νs atTop (𝓝 ν)) (hνs : ∀ n, (νs n).mass ≤ 1) (hμ : μ.mass ≤ 1)
    (hInt :
      ∀ ⦃f : E →ᵇ ℝ⦄, f ∈ 𝒞 →
        Tendsto (fun n ↦ ∫ x, f x ∂(νs n : Measure E)) atTop
          (𝓝 (∫ x, f x ∂(μ : Measure E)))) :
    ν = μ := by
  have hν_mass : ν.mass ≤ 1 := limitMass_le_one_of_tendsto_subprobability hν hνs
  apply FiniteMeasure.toMeasure_injective
  -- Proof comment: both limit measures lie in the subprobability class, so the separating-family
  -- property reduces equality to the agreement of all test integrals from `𝒞`.
  exact IsSeparatingFamilyFor.eq_of_forall_integral_eq hsep
    (by exact ⟨ν, hν_mass, rfl⟩) (by exact ⟨μ, hμ, rfl⟩) <| by
      intro f hf _ _
      rcases hf with ⟨g, hg, rfl⟩
      -- Proof comment: the same real sequence of integrals converges both to the `ν`-integral,
      -- by weak convergence, and to the `μ`-integral, by the separating-family hypothesis.
      exact tendsto_nhds_unique
        ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν) g) (hInt hg)

-- Proof sketch: weak convergence implies tightness by Prohorov's theorem and gives convergence of
-- the integrals of every bounded continuous test function, hence of any separating subfamily. For
-- the converse, combine tightness with relative sequential compactness, pass to weakly convergent
-- subsequences, and use the separating family to identify every subsequential limit with `μ`.
/-- For subprobability finite measures on a Polish space with its Borel measurable structure,
weak convergence to `μ` is equivalent to tightness of the sequence together with convergence of the integrals on some
family of bounded continuous real-valued test functions that separates all finite measures
of mass at most one. -/
theorem tendsto_iff_isTightMeasureSet_and_exists_separating_tests
    (μs : ℕ → FiniteMeasure E) (μ : FiniteMeasure E) (hμ : μ.mass ≤ 1)
    (hμs : ∀ n, (μs n).mass ≤ 1) :
    Tendsto μs atTop (𝓝 μ) ↔
      IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' Set.range μs) ∧
        ∃ 𝒞 : Set (E →ᵇ ℝ),
          IsSeparatingFamilyFor
              (((↑) : FiniteMeasure E → Measure E) ''
                {ν : FiniteMeasure E | ν.mass ≤ 1})
              (((↑) : (E →ᵇ ℝ) → E → ℝ) '' 𝒞) ∧
            ∀ ⦃f : E →ᵇ ℝ⦄, f ∈ 𝒞 →
              Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure E)) atTop
                (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  -- Local instance justification (noncanonical choice): the metric Prokhorov lemmas require a compatible metric inducing the given Polish topology.
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have hRangeMass : ∀ η ∈ Set.range μs, η.mass ≤ 1 := by
    intro η hη
    rcases hη with ⟨n, rfl⟩
    exact hμs n
  constructor
  · intro hweak
    have hRangeSeq :
        ∀ νs : ℕ → FiniteMeasure E, (∀ n, νs n ∈ Set.range μs) →
          ∃ ν : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (νs ∘ φ) atTop (𝓝 ν) := by
      intro νs hνs
      obtain ⟨ν, -, φ, hφ, hν⟩ :=
        hweak.isCompact_insert_range.tendsto_subseq (fun n ↦ Set.mem_insert_of_mem _ (hνs n))
      exact ⟨ν, φ, hφ, hν⟩
    have hTightRange :
        IsTightMeasureSet (((↑) : FiniteMeasure E → Measure E) '' Set.range μs) :=
      isTightMeasureSet_of_exists_tendsto_subseq
        (ℱ := Set.range μs) hRangeMass hRangeSeq
    refine ⟨hTightRange, Set.univ,
      allBoundedContinuous_isSeparatingFamilyForSubprobabilities, ?_⟩
    intro f _
    -- Proof comment: weak convergence is exactly convergence of the integrals of every bounded
    -- continuous test function.
    exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
  · rintro ⟨hTight, 𝒞, hsep, hTest⟩
    -- Proof comment: use the subsequence criterion, then identify every extracted weak limit with
    -- `μ` via the separating family.
    refine Filter.tendsto_of_subseq_tendsto ?_
    intro ns hns
    obtain ⟨ν, φ, hφ, hν⟩ :=
      exists_tendsto_subseq_of_isTightMeasureSet (Set.range μs) hRangeMass hTight (μs ∘ ns) (by
        intro n
        exact ⟨ns n, rfl⟩)
    have hν_eq : ν = μ := by
      refine limit_eq_of_tendsto_on_separatingFamily hsep hν
        (fun n ↦ hμs (ns (φ n))) hμ ?_
      intro f hf
      exact (hTest hf).comp (hns.comp hφ.tendsto_atTop)
    refine ⟨φ, ?_⟩
    change Tendsto ((μs ∘ ns) ∘ φ) atTop (𝓝 μ)
    simpa only [hν_eq] using hν

end Polish

end FiniteMeasure

end MeasureTheory
