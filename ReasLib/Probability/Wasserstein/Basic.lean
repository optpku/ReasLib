/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Coupling
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The extended 1-Wasserstein distance

`ProbabilityTheory.wassersteinDistance` is the infimum over couplings of the
expected distance between the two coordinates. The value is an extended
nonnegative real number.

On a complete second-countable metric space, finite first moments ensure that
the transport cost is integrable for every coupling and that real-valued
1-Lipschitz functions vanishing at the reference point are integrable against
both marginals. The signed difference of their integrals is bounded above by
the cost of any coupling.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]

/-- The extended 1-Wasserstein distance between two probability measures is the infimum, over all
couplings of the measures, of the nonnegative integral of the metric transport cost. -/
@[expose] public def wassersteinDistance (P Q : ProbabilityMeasure E) : ℝ≥0∞ :=
  sInf <| Set.range fun π : Coupling P Q ↦
    ∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
      ∂((π.1 : ProbabilityMeasure (E × E)) : Measure (E × E))

variable [CompleteSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
/-- An anchored real-valued `1`-Lipschitz function is pointwise
dominated by the distance to the anchor. -/
private theorem anchoredLipschitz_norm_le_dist
    (x₀ : E) {f : E → ℝ} (hf₀ : f x₀ = 0) (hfLip : LipschitzWith 1 f) :
    ∀ x, ‖f x‖ ≤ dist x x₀ := by
  intro x
  -- Proof comment: the `1`-Lipschitz bound controls the oscillation between `x` and the anchor,
  -- and the anchor normalization turns that oscillation into `‖f x‖`.
  simpa [Real.dist_eq, hf₀] using hfLip.dist_le_mul x x₀

/-- The anchored first-moment assumption makes every anchored
`1`-Lipschitz test function integrable. -/
public theorem anchoredLipschitz_integrable_of_integrableDist
    (x₀ : E) (μ : ProbabilityMeasure E) {f : E → ℝ} (hf₀ : f x₀ = 0)
    (hfLip : LipschitzWith 1 f)
    (hμ : Integrable (fun x ↦ dist x x₀) (μ : Measure E)) :
    Integrable f (μ : Measure E) := by
  -- Proof comment: the anchored Lipschitz bound lets us dominate `‖f‖` by the already
  -- integrable distance function.
  refine Integrable.mono' hμ hfLip.continuous.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (anchoredLipschitz_norm_le_dist x₀ hf₀ hfLip)

/-- If a coupling has marginals with finite first moment at `x₀`, then
its transport cost `dist z.1 z.2` is integrable. -/
public theorem couplingDist_integrable_of_integrableDist
    (x₀ : E) {P Q : ProbabilityMeasure E} {π : ProbabilityMeasure (E × E)}
    (hπ : IsCoupling π P Q)
    (hP : Integrable (fun x ↦ dist x x₀) (P : Measure E))
    (hQ : Integrable (fun x ↦ dist x x₀) (Q : Measure E)) :
    Integrable (fun z : E × E ↦ dist z.1 z.2) (π : Measure (E × E)) := by
  rcases hπ with ⟨hfst, hsnd⟩
  have hfstInt :
      Integrable (fun z : E × E ↦ dist z.1 x₀) (π : Measure (E × E)) := by
    -- Proof comment: the first marginal identity transports the first-moment hypothesis from `P`
    -- back to the coupling.
    have hfstMap :
        Integrable (fun x ↦ dist x x₀) ((π : Measure (E × E)).fst) := by
      rw [hfst]
      exact hP
    simpa [Measure.fst, Function.comp_def] using hfstMap.comp_measurable measurable_fst
  have hsndInt :
      Integrable (fun z : E × E ↦ dist z.2 x₀) (π : Measure (E × E)) := by
    -- Proof comment: the same pullback argument transports the second first-moment hypothesis
    -- from `Q` to the coupling.
    have hsndMap :
        Integrable (fun x ↦ dist x x₀) ((π : Measure (E × E)).snd) := by
      rw [hsnd]
      exact hQ
    simpa [Measure.snd, Function.comp_def] using hsndMap.comp_measurable measurable_snd
  -- Proof comment: the triangle inequality bounds the transport cost by the sum of the two
  -- anchored distance coordinates, both already known to be integrable.
  refine Integrable.mono' (hfstInt.add hsndInt)
    ((continuous_fst.dist continuous_snd).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun z ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (dist_nonneg : 0 ≤ dist z.1 z.2)] using
      dist_triangle_right z.1 z.2 x₀

/-- For two laws with finite first moments at the anchor, the signed integral difference of an
anchored 1-Lipschitz test is bounded above by the cost of any coupling of the laws. -/
public theorem lipschitzIntegralDifference_le_couplingCost
    (x₀ : E) {P Q : ProbabilityMeasure E} {π : ProbabilityMeasure (E × E)}
    (hπ : IsCoupling π P Q) {f : E → ℝ} (hf₀ : f x₀ = 0) (hfLip : LipschitzWith 1 f)
    (hP : Integrable (fun x ↦ dist x x₀) (P : Measure E))
    (hQ : Integrable (fun x ↦ dist x x₀) (Q : Measure E)) :
    ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E) ≤
      (∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
        ∂((π : ProbabilityMeasure (E × E)) : Measure (E × E))).toReal := by
  rcases hπ with ⟨hfst, hsnd⟩
  have hfIntP : Integrable f (P : Measure E) :=
    anchoredLipschitz_integrable_of_integrableDist x₀ P hf₀ hfLip hP
  have hfIntQ : Integrable f (Q : Measure E) :=
    anchoredLipschitz_integrable_of_integrableDist x₀ Q hf₀ hfLip hQ
  have hfIntFst :
      Integrable (fun z : E × E ↦ f z.1) (π : Measure (E × E)) := by
    -- Proof comment: rewrite the first marginal integral through `Prod.fst` and pull the
    -- integrability back along the projection.
    have hfMap :
        Integrable f ((π : Measure (E × E)).fst) := by
      rw [hfst]
      exact hfIntP
    simpa [Measure.fst, Function.comp_def] using hfMap.comp_measurable measurable_fst
  have hfIntSnd :
      Integrable (fun z : E × E ↦ f z.2) (π : Measure (E × E)) := by
    -- Proof comment: the second coordinate is handled by the same projection argument.
    have hfMap :
        Integrable f ((π : Measure (E × E)).snd) := by
      rw [hsnd]
      exact hfIntQ
    simpa [Measure.snd, Function.comp_def] using hfMap.comp_measurable measurable_snd
  have hfstIntegral :
      ∫ z : E × E, f z.1 ∂(π : Measure (E × E)) = ∫ x, f x ∂(P : Measure E) := by
    -- Proof comment: replace the first-coordinate integral under the coupling by the integral
    -- against the first marginal, then use the coupling identity.
    calc
      ∫ z : E × E, f z.1 ∂(π : Measure (E × E)) =
          ∫ x, f x ∂((π : Measure (E × E)).fst) := by
        simpa [Measure.fst] using
          (MeasureTheory.integral_map (μ := (π : Measure (E × E)))
            measurable_fst.aemeasurable (f := f)
            hfLip.continuous.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂(P : Measure E) := by rw [hfst]
  have hsndIntegral :
      ∫ z : E × E, f z.2 ∂(π : Measure (E × E)) = ∫ x, f x ∂(Q : Measure E) := by
    -- Proof comment: the second marginal identity yields the same rewrite for `Q`.
    calc
      ∫ z : E × E, f z.2 ∂(π : Measure (E × E)) =
          ∫ x, f x ∂((π : Measure (E × E)).snd) := by
        simpa [Measure.snd] using
          (MeasureTheory.integral_map (μ := (π : Measure (E × E)))
            measurable_snd.aemeasurable (f := f)
            hfLip.continuous.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂(Q : Measure E) := by rw [hsnd]
  have hdiffIntegral :
      ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E) =
        ∫ z : E × E, (f z.1 - f z.2) ∂(π : Measure (E × E)) := by
    -- Proof comment: after both marginal rewrites, the dual difference becomes the integral of
    -- the pointwise oscillation along the coupling.
    calc
      ∫ x, f x ∂(P : Measure E) - ∫ x, f x ∂(Q : Measure E) =
          ∫ z : E × E, f z.1 ∂(π : Measure (E × E)) -
            ∫ z : E × E, f z.2 ∂(π : Measure (E × E)) := by
        rw [hfstIntegral, hsndIntegral]
      _ = ∫ z : E × E, (f z.1 - f z.2) ∂(π : Measure (E × E)) := by
        rw [← MeasureTheory.integral_sub hfIntFst hfIntSnd]
  have hcostInt :
      Integrable (fun z : E × E ↦ dist z.1 z.2) (π : Measure (E × E)) :=
    couplingDist_integrable_of_integrableDist x₀ ⟨hfst, hsnd⟩ hP hQ
  have hpointwise :
      ∀ z : E × E, ‖f z.1 - f z.2‖ ≤ dist z.1 z.2 := by
    intro z
    -- Proof comment: the `1`-Lipschitz bound turns the oscillation of `f` into the ambient
    -- metric distance between the coupled points.
    simpa [Real.dist_eq] using hfLip.dist_le_mul z.1 z.2
  have hcostEq :
      ∫ z : E × E, dist z.1 z.2 ∂(π : Measure (E × E)) =
        (∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
          ∂((π : ProbabilityMeasure (E × E)) : Measure (E × E))).toReal := by
    -- Proof comment: the cost integrand is nonnegative, so its real integral agrees with the
    -- `toReal` of the nonnegative Lebesgue integral.
    exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ dist_nonneg)
      ((continuous_fst.dist continuous_snd).aestronglyMeasurable)
  have hnorm :
      ‖∫ z : E × E, (f z.1 - f z.2) ∂(π : Measure (E × E))‖ ≤
        (∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
          ∂((π : ProbabilityMeasure (E × E)) : Measure (E × E))).toReal := by
    -- Proof comment: bound the norm of the oscillation integral by the real transport cost and
    -- then rewrite that real cost as the `toReal` of the coupling lintegral.
    calc
      ‖∫ z : E × E, (f z.1 - f z.2) ∂(π : Measure (E × E))‖ ≤
          ∫ z : E × E, dist z.1 z.2 ∂(π : Measure (E × E)) := by
        refine MeasureTheory.norm_integral_le_of_norm_le hcostInt ?_
        exact Filter.Eventually.of_forall hpointwise
      _ = (∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
          ∂((π : ProbabilityMeasure (E × E)) : Measure (E × E))).toReal := hcostEq
  -- Proof comment: the signed integral difference is bounded by the absolute oscillation, which
  -- is already controlled by the coupling cost.
  have haux :
      ∫ z : E × E, (f z.1 - f z.2) ∂(π : Measure (E × E)) ≤
        (∫⁻ z : E × E, ENNReal.ofReal (dist z.1 z.2)
          ∂((π : ProbabilityMeasure (E × E)) : Measure (E × E))).toReal := by
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hnorm)
  simpa [hdiffIntegral] using haux

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
/-- Clamping an anchored `1`-Lipschitz witness to `[-R, R]` preserves
the anchor normalization and the `1`-Lipschitz constant. -/
private theorem clampAnchoredWitness_zero_lipschitz
    (x₀ : E) {f : E → ℝ} (hf₀ : f x₀ = 0) (hfLip : LipschitzWith 1 f) {R : ℝ}
    (hR : 0 ≤ R) :
    let g : E → ℝ := fun x ↦ (Set.projIcc (-R) R (neg_le_self hR) (f x) : ℝ)
    g x₀ = 0 ∧ LipschitzWith 1 g := by
  let g : E → ℝ := fun x ↦ (Set.projIcc (-R) R (neg_le_self hR) (f x) : ℝ)
  have hprojLip :
      LipschitzWith 1 fun t : ℝ ↦ (Set.projIcc (-R) R (neg_le_self hR) t : ℝ) := by
    -- Proof comment: projection to a closed interval is itself `1`-Lipschitz on `ℝ`.
    simpa only [Function.comp_def, one_mul] using
      (LipschitzWith.subtype_val (Set.Icc (-R) R)).comp
        (LipschitzWith.projIcc (neg_le_self hR))
  have hgLip : LipschitzWith 1 g := by
    -- Proof comment: compose the interval projection with the original witness.
    simpa [g, Function.comp_def] using hprojLip.comp hfLip
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (-R) R := by
    constructor <;> linarith
  have hg₀ : g x₀ = 0 := by
    -- Proof comment: the anchor value is already in the clamp interval, so projection fixes it.
    change ((Set.projIcc (-R) R (neg_le_self hR) (f x₀) : Set.Icc (-R) R) : ℝ) = 0
    rw [hf₀]
    simpa using congrArg (fun z : Set.Icc (-R) R => (z : ℝ))
      (Set.projIcc_of_mem (a := -R) (b := R) (h := neg_le_self hR) hzero_mem)
  exact ⟨hg₀, hgLip⟩

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
/-- On points whose distance to the anchor is at most `R`, clamping an
anchored `1`-Lipschitz witness to `[-R, R]` does not change its value. -/
private theorem clampAnchoredWitness_eq_self_of_dist_le
    (x₀ : E) {f : E → ℝ} (hf₀ : f x₀ = 0) (hfLip : LipschitzWith 1 f) {R : ℝ}
    (hR : 0 ≤ R) {x : E} (hx : dist x x₀ ≤ R) :
    (Set.projIcc (-R) R (neg_le_self hR) (f x) : ℝ) = f x := by
  have hfx_abs : ‖f x‖ ≤ R := by
    -- Proof comment: the anchored Lipschitz estimate puts `f x` inside the clamp interval.
    exact le_trans (anchoredLipschitz_norm_le_dist x₀ hf₀ hfLip x) hx
  have hfx_mem : f x ∈ Set.Icc (-R) R := by
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hfx_abs)
  simpa using congrArg (fun z : Set.Icc (-R) R => (z : ℝ))
    (Set.projIcc_of_mem (a := -R) (b := R) (h := neg_le_self hR) hfx_mem)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
/-- The pointwise error between an anchored `1`-Lipschitz witness and
its clamp to `[-R, R]` is controlled by the distance to the anchor. -/
private theorem clampAnchoredWitness_sub_norm_le_dist
    (x₀ : E) {f : E → ℝ} (hf₀ : f x₀ = 0) (hfLip : LipschitzWith 1 f) {R : ℝ}
    (hR : 0 ≤ R) :
    ∀ x, ‖f x - (Set.projIcc (-R) R (neg_le_self hR) (f x) : ℝ)‖ ≤ dist x x₀ := by
  intro x
  let c : ℝ := (Set.projIcc (-R) R (neg_le_self hR) (f x) : ℝ)
  have hc_mem : c ∈ Set.uIcc (0 : ℝ) (f x) := by
    by_cases hfx_nonneg : 0 ≤ f x
    · by_cases hfx_le_R : f x ≤ R
      · have hc_eq : c = f x := by
          have hfx_mem : f x ∈ Set.Icc (-R) R := by
            constructor <;> linarith
          unfold c
          simpa using congrArg (fun z : Set.Icc (-R) R => (z : ℝ))
            (Set.projIcc_of_mem (a := -R) (b := R) (h := neg_le_self hR) hfx_mem)
        rw [hc_eq]
        exact Set.mem_uIcc_of_le hfx_nonneg le_rfl
      · have hR_le_fx : R ≤ f x := le_of_not_ge hfx_le_R
        have hc_eq : c = R := by
          unfold c
          simpa using congrArg (fun z : Set.Icc (-R) R => (z : ℝ))
            (Set.projIcc_of_right_le
              (a := -R) (b := R) (h := neg_le_self hR) hR_le_fx)
        rw [hc_eq]
        exact Set.mem_uIcc_of_le hR hR_le_fx
    · have hfx_le_zero : f x ≤ 0 := le_of_not_ge hfx_nonneg
      by_cases hnegR_le_fx : -R ≤ f x
      · have hc_eq : c = f x := by
          have hfx_mem : f x ∈ Set.Icc (-R) R := by
            constructor
            · exact hnegR_le_fx
            · linarith
          unfold c
          simpa using congrArg (fun z : Set.Icc (-R) R => (z : ℝ))
            (Set.projIcc_of_mem (a := -R) (b := R) (h := neg_le_self hR) hfx_mem)
        rw [hc_eq]
        exact Set.mem_uIcc_of_ge le_rfl hfx_le_zero
      · have hfx_le_negR : f x ≤ -R := le_of_not_ge hnegR_le_fx
        have hc_eq : c = -R := by
          unfold c
          simpa using congrArg (fun z : Set.Icc (-R) R => (z : ℝ))
            (Set.projIcc_of_le_left
              (a := -R) (b := R) (h := neg_le_self hR) hfx_le_negR)
        rw [hc_eq]
        exact Set.mem_uIcc_of_ge hfx_le_negR (by linarith)
  have hclamp :
      ‖f x - c‖ ≤ ‖f x‖ := by
    -- Proof comment: the symmetric clamp stays on the segment between `0` and `f x`.
    simpa [Real.norm_eq_abs] using
      (Set.abs_sub_right_of_mem_uIcc (a := (0 : ℝ)) (b := f x) (c := c) hc_mem)
  exact le_trans hclamp (anchoredLipschitz_norm_le_dist x₀ hf₀ hfLip x)

/-- Clamping an anchored `1`-Lipschitz witness yields another test
function that is integrable under every probability measure with finite first moment. -/
private theorem clampAnchoredWitness_integrable_of_integrableDist
    (x₀ : E) (μ : ProbabilityMeasure E) {f : E → ℝ} (hf₀ : f x₀ = 0)
    (hfLip : LipschitzWith 1 f) {R : ℝ} (hR : 0 ≤ R)
    (hμ : Integrable (fun x ↦ dist x x₀) (μ : Measure E)) :
    Integrable (fun x ↦ (Set.projIcc (-R) R (neg_le_self hR) (f x) : ℝ)) (μ : Measure E) := by
  obtain ⟨hg₀, hgLip⟩ :=
    clampAnchoredWitness_zero_lipschitz x₀ hf₀ hfLip (R := R) hR
  -- Proof comment: after the clamp, the witness is still anchored and `1`-Lipschitz, so the
  -- existing first-moment integrability lemma applies unchanged.
  simpa using
    (anchoredLipschitz_integrable_of_integrableDist x₀ μ hg₀ hgLip hμ)

end ProbabilityTheory
