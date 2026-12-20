/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.LipschitzTests
public import ReasLib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma

/-!
# Vague convergence of Radon measures

Vague convergence means convergence of integrals against every compactly
supported continuous real function. The same tests define the vague topology
on Radon measures. On locally compact metric Borel spaces, they separate Radon
measures, giving uniqueness of vague limits and a Hausdorff topology. In the
locally compact Polish setting, the mass of the limit is bounded by the
liminf of the masses along the sequence.
-/

@[expose] public section

open Filter Topology
open scoped CompactlySupported Topology

namespace MeasureTheory

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- A sequence of measures converges vaguely to a measure if every term and the limit are Radon
and the integrals of every compactly supported continuous real-valued test function converge to
its integral against the limit. -/
def radonMeasureVaguelyConvergesTo (μs : ℕ → Measure E) (μ : Measure E) : Prop :=
  IsRadonMeasure μ ∧
    (∀ n, IsRadonMeasure (μs n)) ∧
    ∀ f : C_c(E, ℝ),
      Tendsto (fun n ↦ ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ))

/-- Vague convergence is equivalent to the limit and every term of the sequence being Radon and
the integrals against all compactly supported continuous real-valued test functions converging
to the corresponding integrals against the limit. -/
theorem radonMeasureVaguelyConvergesTo_iff
    (μs : ℕ → Measure E) (μ : Measure E) :
    radonMeasureVaguelyConvergesTo μs μ ↔
      IsRadonMeasure μ ∧
        (∀ n, IsRadonMeasure (μs n)) ∧
        ∀ f : C_c(E, ℝ),
          Tendsto (fun n ↦ ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ)) :=
  Iff.rfl

namespace FiniteMeasure

open scoped NNReal

/-- Scaling a vaguely convergent sequence of finite measures and its limit by the same
nonnegative real scalar preserves vague convergence. -/
lemma radonMeasureVaguelyConvergesTo_nnreal_smul
    (c : NNReal) {μs : ℕ → FiniteMeasure E} {μ : FiniteMeasure E}
    (h :
      radonMeasureVaguelyConvergesTo (fun n ↦ (μs n : Measure E)) (μ : Measure E)) :
    radonMeasureVaguelyConvergesTo
      (fun n ↦ ((c • μs n : FiniteMeasure E) : Measure E))
      ((c • μ : FiniteMeasure E) : Measure E) := by
  rw [radonMeasureVaguelyConvergesTo_iff] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · unfold IsRadonMeasure
    exact ⟨inferInstance,
      by simpa only [FiniteMeasure.toMeasure_smul] using
        (@Measure.InnerRegular.smul_nnreal _ _ _ _ h.1.innerRegular c),
      inferInstance⟩
  · intro n
    unfold IsRadonMeasure
    exact ⟨inferInstance,
      by simpa only [FiniteMeasure.toMeasure_smul] using
        (@Measure.InnerRegular.smul_nnreal _ _ _ _ (h.2.1 n).innerRegular c),
      inferInstance⟩
  intro f
  -- Proof comment: every compactly supported test integral scales by the same fixed scalar.
  have hScaled :
      Tendsto (fun n ↦ (c : ℝ) * ∫ x, f x ∂(μs n : Measure E)) atTop
        (𝓝 ((c : ℝ) * ∫ x, f x ∂(μ : Measure E))) := by
    exact tendsto_const_nhds.mul (h.2.2 f)
  simpa [FiniteMeasure.toMeasure_smul, integral_smul_measure, NNReal.smul_def, smul_eq_mul,
    mul_comm, mul_left_comm, mul_assoc] using hScaled

end FiniteMeasure

/-- Two vague limits of a sequence of Radon measures on a locally compact metric Borel space
have equal integrals against every compactly supported continuous real-valued test function. -/
theorem radonMeasureVaguelyConvergesTo.integral_eq [BorelSpace E] [LocallyCompactSpace E]
    {μ ν : Measure E} {μs : ℕ → Measure E}
    (hμ : radonMeasureVaguelyConvergesTo μs μ)
    (hν : radonMeasureVaguelyConvergesTo μs ν) :
    ∀ g : C_c(E, ℝ), ∫ x, g x ∂μ = ∫ x, g x ∂ν := by
  rw [radonMeasureVaguelyConvergesTo_iff] at hμ hν
  intro g
  exact tendsto_nhds_unique (hμ.2.2 g) (hν.2.2 g)

/-- Two vague limits of a sequence of Radon measures on a locally compact metric Borel space
have equal integrals against each compactly supported `[0,1]`-valued `1`-Lipschitz test
function integrable with respect to both limits. -/
theorem radonMeasureVaguelyConvergesTo.integral_eq_on_lipschitzTests
    [BorelSpace E] [LocallyCompactSpace E] {μ ν : Measure E} {μs : ℕ → Measure E}
    (hμ : radonMeasureVaguelyConvergesTo μs μ)
    (hν : radonMeasureVaguelyConvergesTo μs ν) :
    ∀ ⦃f : E → ℝ⦄,
      f ∈ (((↑) : C_c(E, ℝ) → E → ℝ) '' LipschitzTests.compactlySupported E) →
        Integrable f μ → Integrable f ν → ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  intro f hf _ _
  rcases hf with ⟨g, -, rfl⟩
  exact hμ.integral_eq hν g

/-- On a locally compact metric Borel space, a sequence of Radon measures has at most one vague
limit. Convergence of the integrals of compactly supported continuous real-valued tests determines
the Radon limit measure. -/
theorem radonMeasureVaguelyConvergesTo.unique [BorelSpace E] [LocallyCompactSpace E]
    {μ ν : Measure E} {μs : ℕ → Measure E}
    (hμ : radonMeasureVaguelyConvergesTo μs μ)
    (hν : radonMeasureVaguelyConvergesTo μs ν) : μ = ν := by
  have hμ_radon := ((radonMeasureVaguelyConvergesTo_iff μs μ).1 hμ).1
  have hν_radon := ((radonMeasureVaguelyConvergesTo_iff μs ν).1 hν).1
  refine IsSeparatingFamilyFor.eq_of_forall_integral_eq
    (LipschitzTests.isSeparatingFamilyFor_radon_compact (E := E)) hμ_radon hν_radon ?_
  intro f hf hfμ hfν
  exact hμ.integral_eq_on_lipschitzTests hν hf hfμ hfν

/-- A sequence of Radon measures converges vaguely to a Radon measure if each compactly supported
continuous real test function eventually has the same integral as against the limit measure. -/
theorem radonMeasureVaguelyConvergesTo_of_eventuallyEq_integral
    (μs : ℕ → Measure E) (μ : Measure E) (hμ : IsRadonMeasure μ)
    (hμs : ∀ n, IsRadonMeasure (μs n))
    (h : ∀ f : C_c(E, ℝ), ∀ᶠ n in atTop, ∫ x, f x ∂μs n = ∫ x, f x ∂μ) :
    radonMeasureVaguelyConvergesTo μs μ :=
  (radonMeasureVaguelyConvergesTo_iff μs μ).2
    ⟨hμ, hμs, fun f ↦ tendsto_nhds_of_eventually_eq (h f)⟩

/-- For a vaguely convergent sequence of Radon measures on a locally compact Polish Borel
metric space, the limit measure of any compact set is bounded by the liminf of the total masses. -/
theorem measure_compact_le_liminf_total_mass_of_vaguely_converges
    [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    {μ : Measure E} {μs : ℕ → Measure E}
    (h : radonMeasureVaguelyConvergesTo μs μ) {K : Set E} (hK : IsCompact K) :
    μ K ≤ liminf (fun n ↦ μs n Set.univ) atTop := by
  rcases h with ⟨hμ, -, htest⟩
  obtain ⟨f, hf_one, -, hf_compactSupport, hf_range⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty _)
  let g : C_c(E, ℝ) := ⟨f, hf_compactSupport⟩
  have hg_integrable : Integrable (g : E → ℝ) μ :=
    @Continuous.integrable_of_hasCompactSupport E ℝ _ _ _ μ _ (g : E → ℝ)
      (@isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure E _ _ μ hμ.locallyFinite)
      g.continuous g.hasCompactSupport
  -- Compare the mass of the compact set with the integral of the cutoff.
  have hμK_le_integral : μ K ≤ ENNReal.ofReal (∫ x, g x ∂μ) :=
    hg_integrable.measure_le_integral (Eventually.of_forall fun x ↦ (hf_range x).1)
      (fun x hx ↦ (hf_one hx).ge)
  -- The cutoff takes values in [0, 1], so each integral is bounded by the total mass.
  have hIntegral_le_measure (n : ℕ) :
      ENNReal.ofReal (∫ x, g x ∂μs n) ≤ μs n Set.univ := by
    refine integral_le_measure (μ := μs n) (s := Set.univ) (fun x _ ↦ (hf_range x).2) ?_
    intro x hx
    simp at hx
  have hg_tendsto :
      Tendsto (fun n ↦ ENNReal.ofReal (∫ x, g x ∂μs n)) atTop
        (𝓝 (ENNReal.ofReal (∫ x, g x ∂μ))) :=
    ENNReal.tendsto_ofReal (htest g)
  -- Identify the limit cutoff integral with the liminf and compare pointwise with total masses.
  calc
    μ K ≤ ENNReal.ofReal (∫ x, g x ∂μ) := hμK_le_integral
    _ = liminf (fun n ↦ ENNReal.ofReal (∫ x, g x ∂μs n)) atTop := hg_tendsto.liminf_eq.symm
    _ ≤ liminf (fun n ↦ μs n Set.univ) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall hIntegral_le_measure)

/-- For a vaguely convergent sequence of Radon measures on a locally compact Polish Borel
metric space, the total mass of the limit is bounded by the liminf of the total masses. -/
theorem measure_univ_le_liminf_of_vaguely_converges
    [BorelSpace E] [LocallyCompactSpace E] [PolishSpace E]
    {μ : Measure E} {μs : ℕ → Measure E}
    (h : radonMeasureVaguelyConvergesTo μs μ) :
    μ Set.univ ≤ liminf (fun n ↦ μs n Set.univ) atTop := by
  -- Replace the total mass by the supremum over compact subsets and use the compact estimate.
  calc
    μ Set.univ = ⨆ (K : Set E) (_ : K ⊆ Set.univ) (_ : IsCompact K), μ K :=
      @MeasurableSet.measure_eq_iSup_isCompact E _ _ Set.univ MeasurableSet.univ μ h.1.innerRegular
    _ ≤ liminf (fun n ↦ μs n Set.univ) atTop :=
      iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦
        measure_compact_le_liminf_total_mass_of_vaguely_converges h hK

namespace IsRadonMeasure

noncomputable section

variable [BorelSpace E]

/-- A Radon subtype element carries the Radon property of its underlying measure. -/
theorem of_subtype (μ : { μ : Measure E // IsRadonMeasure μ }) :
    IsRadonMeasure (μ : Measure E) :=
  μ.2

/-- The underlying measure of a Radon subtype element is locally finite. -/
instance instIsLocallyFiniteMeasure
    (μ : { μ : Measure E // IsRadonMeasure μ }) :
    IsLocallyFiniteMeasure (μ : Measure E) :=
  IsRadonMeasure.locallyFinite μ.2

/-- Integration against a compactly supported continuous real-valued test function on the Radon
measure space `𝓜(E)`. -/
def vagueIntegral (f : C_c(E, ℝ)) : { μ : Measure E // IsRadonMeasure μ } → ℝ :=
  fun μ ↦ ∫ x, f x ∂(μ : Measure E)

omit [BorelSpace E] in
/-- A vague test coordinate evaluates to the test integral against the underlying measure. -/
@[simp] theorem vagueIntegral_apply (f : C_c(E, ℝ))
    (μ : { μ : Measure E // IsRadonMeasure μ }) :
    vagueIntegral f μ = ∫ x, f x ∂(μ : Measure E) :=
  rfl

/-- The vague topology on Radon measures: the coarsest topology making every compactly supported
continuous real-valued test-function integral continuous. -/
@[reducible] def vagueTopology (E : Type*) [MetricSpace E] [MeasurableSpace E] [BorelSpace E] :
    TopologicalSpace { μ : Measure E // IsRadonMeasure μ } :=
  ⨅ f : C_c(E, ℝ),
    TopologicalSpace.induced (vagueIntegral f) inferInstance

/-- The subtype of Radon measures carries the vague topology of compactly supported tests. -/
instance instTopologicalSpace :
    TopologicalSpace { μ : Measure E // IsRadonMeasure μ } :=
  vagueTopology E

/-- The full coordinate map
`μ ↦ (f ↦ vagueIntegral f μ)` embeds the Radon-measure subtype into the product of the real
test-integral coordinates. -/
lemma isEmbedding_vagueIntegral
    [LocallyCompactSpace E] :
    IsEmbedding (fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
      fun f : C_c(E, ℝ) ↦ vagueIntegral f μ) := by
  let coord : { μ : Measure E // IsRadonMeasure μ } → Π f : C_c(E, ℝ), ℝ :=
    fun μ f ↦ vagueIntegral f μ
  have hInducing : IsInducing coord := by
    -- Proof comment: the vague topology is defined as the infimum of the induced coordinate
    -- topologies, so it is exactly the topology induced by the combined product map.
    simpa [coord, vagueTopology] using
      (inducing_iInf_to_pi (fun f : C_c(E, ℝ) ↦ vagueIntegral f))
  have hInjective : Function.Injective coord := by
    -- Proof comment: equality of all compactly supported continuous test integrals lets the
    -- separating-family theorem recover equality of the underlying Radon measures.
    intro μ ν hcoord
    apply Subtype.ext
    let hsep :
        IsSeparatingFamilyFor {μ : Measure E | IsRadonMeasure μ}
          (((↑) : C_c(E, ℝ) → E → ℝ) ''
            LipschitzTests.compactlySupported E) :=
      LipschitzTests.isSeparatingFamilyFor_radon_compact
    exact
      IsSeparatingFamilyFor.eq_of_forall_integral_eq hsep μ.2 ν.2 <| by
      intro g hg _ _
      rcases hg with ⟨g0, -, rfl⟩
      simpa [coord, vagueIntegral_apply] using congrFun hcoord g0
  exact ⟨hInducing, hInjective⟩

/-- The vague topology on Radon measures over a locally compact metric Borel space is Hausdorff. -/
instance instT2Space
    [LocallyCompactSpace E] :
    T2Space { μ : Measure E // IsRadonMeasure μ } := by
  -- Proof comment: once the vague topology is realized as an embedding into a product of Hausdorff
  -- coordinate spaces, Hausdorffness is inherited from the ambient product.
  exact isEmbedding_vagueIntegral.t2Space

/-- Convergence in the Radon vague topology is convergence of every compactly supported
continuous real test integral along the same filter. -/
theorem tendsto_vague_iff {ι : Type*} {l : Filter ι}
    {μs : ι → {μ : Measure E // IsRadonMeasure μ}}
    {μ : {μ : Measure E // IsRadonMeasure μ}} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ f : C_c(E, ℝ), Tendsto (fun i ↦ vagueIntegral f (μs i)) l (𝓝 (vagueIntegral f μ)) := by
  change Tendsto μs l (@nhds _ (vagueTopology E) μ) ↔ _
  simp [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff, Function.comp_def]

/-- For a sequence in the Radon subtype, convergence in the vague topology is equivalent to
vague convergence of the underlying measures. -/
theorem tendsto_atTop_iff_vaguelyConvergesTo
    (μs : ℕ → {μ : Measure E // IsRadonMeasure μ})
    (μ : {μ : Measure E // IsRadonMeasure μ}) :
    Tendsto μs atTop (𝓝 μ) ↔ radonMeasureVaguelyConvergesTo (fun n ↦ (μs n).val) μ.val := by
  rw [tendsto_vague_iff, radonMeasureVaguelyConvergesTo_iff]
  simp only [vagueIntegral_apply, μ.property, (fun n ↦ (μs n).property), forall_const, true_and]

end

end IsRadonMeasure

end MeasureTheory
