module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ReasLib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  MeasureTheory.ProbabilityMeasure.map P hf.measurable.aemeasurable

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
    ((MeasureTheory.ProbabilityMeasure.map P hf.measurable.aemeasurable :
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
again second countable. -/
private theorem onePoint_secondCountable
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X] :
    SecondCountableTopology (OnePoint X) := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨bX, hbX_count, -, hbX_basis⟩ := TopologicalSpace.exists_countable_basis X
  let Binf : Set (Set (OnePoint X)) :=
    {s | ∃ n : ℕ, s = (((↑) : X → OnePoint X) '' (K n : Set X))ᶜ}
  let B : Set (Set (OnePoint X)) :=
    ((fun s : Set X ↦ ((↑) : X → OnePoint X) '' s) '' bX) ∪ Binf
  have hBopen : ∀ s ∈ B, IsOpen s := by
    intro s hs
    rcases hs with hs | hs
    · rcases hs with ⟨u, hu, rfl⟩
      -- Proof comment: the `X`-side basis sets stay open after applying the open embedding
      -- `X ↪ OnePoint X`.
      exact OnePoint.isOpen_image_coe.2 (hbX_basis.isOpen hu)
    · rcases hs with ⟨n, rfl⟩
      -- Proof comment: neighborhoods of `∞` come from complements of compact exhaustion pieces.
      exact (OnePoint.isClosed_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩).isOpen_compl
  have hBnhds : ∀ x u, x ∈ u → IsOpen u → ∃ v ∈ B, x ∈ v ∧ v ⊆ u := by
    intro x u hx hu
    cases x using OnePoint.rec with
    | infty =>
        have hu_nhds : u ∈ 𝓝 (OnePoint.infty : OnePoint X) := hu.mem_nhds hx
        obtain ⟨t, htc, htu⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hu_nhds
        rcases htc with ⟨_, htcompact⟩
        rcases K.exists_superset_of_isCompact htcompact with ⟨n, htn⟩
        refine ⟨(((↑) : X → OnePoint X) '' (K n : Set X))ᶜ, Or.inr ⟨n, rfl⟩, ?_, ?_⟩
        · -- Proof comment: `∞` is never in the embedded copy of `X`.
          simp [OnePoint.coe_ne_infty]
        · -- Proof comment: once a compact set is absorbed by some exhaustion piece, the
          -- corresponding complement neighborhood of `∞` is already contained in `u`.
          have himage : ((↑) : X → OnePoint X) '' t ⊆ ((↑) : X → OnePoint X) '' (K n : Set X) := by
            intro y hy
            rcases hy with ⟨z, hz, rfl⟩
            exact ⟨z, htn hz, rfl⟩
          have hsubset :
              (((↑) : X → OnePoint X) '' (K n : Set X))ᶜ ⊆
                ((↑) '' tᶜ : Set (OnePoint X)) ∪ {OnePoint.infty} := by
            simpa [OnePoint.compl_image_coe] using Set.compl_subset_compl.2 himage
          exact hsubset.trans htu
    | coe x =>
        have hu_pre : IsOpen (((↑) : X → OnePoint X) ⁻¹' u) :=
          OnePoint.continuous_coe.isOpen_preimage _ hu
        have hx_pre : x ∈ ((↑) : X → OnePoint X) ⁻¹' u := by
          simpa using hx
        rcases hbX_basis.exists_subset_of_mem_open hx_pre hu_pre with ⟨v, hv, hxv, hvu⟩
        refine ⟨((↑) : X → OnePoint X) '' v, Or.inl ⟨v, hv, rfl⟩, by simpa using hxv, ?_⟩
        -- Proof comment: inside the open copy of `X`, the ambient neighborhood basis is just the
        -- transported countable basis of `X`.
        intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        exact hvu hz
  have hBbasis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hBopen hBnhds
  have hBinf_eq :
      Binf = Set.range (fun n : ℕ => (((↑) : X → OnePoint X) '' (K n : Set X))ᶜ) := by
    ext s
    simp [Binf, eq_comm]
  have hBinf_count : Binf.Countable := by
    rw [hBinf_eq]
    exact Set.countable_range _
  exact hBbasis.secondCountableTopology ((hbX_count.image _).union hBinf_count)

/-- The one-point compactification of a locally compact Polish space is
again Polish. -/
private theorem onePoint_polish
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X] :
    PolishSpace (OnePoint X) := by
  -- Local instance justification (proof-local temporary data): the countable compactification basis is constructed above and used here for Urysohn metrizability.
  letI : SecondCountableTopology (OnePoint X) := onePoint_secondCountable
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

end MeasureTheory
