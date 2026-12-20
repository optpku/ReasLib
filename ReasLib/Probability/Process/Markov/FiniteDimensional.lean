/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Realization
public import ReasLib.Probability.Process.FiniteHistory
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Integral
import Mathlib.Tactic.FinCases

/-!
# Finite-dimensional laws of discrete Markov chains

Appending an observation at a later time extends the law of the earlier
tuple by the transition kernel raised to the intervening time gap,
evaluated at the last coordinate of that tuple. This gives a recursion
for ordered observations and shows that two realizations with the same
one-step kernel and starting state have equal joint laws at strictly
increasing finite tuples of times starting at zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- After splitting a successor tuple into its prefix tuple and final
state, the resulting law is the product of the prefix law with the appropriate kernel power. -/
lemma orderedTupleLawSucc_eq_compProd_kernelPow
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ κ₁ ^ n) P X]
    (x : E) {m : ℕ} (times : Fin (m + 2) → ℕ) (htimes : StrictMono times) :
    let prefixTimes : Fin (m + 1) → ℕ := fun i ↦ times i.castSucc
    let prefixTuple : Ω → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
    let sPrev : ℕ := prefixTimes (Fin.last m)
    let sLast : ℕ := times (Fin.last (m + 1))
    let gap : ℕ := sLast - sPrev
    let stepKernel : Kernel (Fin (m + 1) → E) E :=
      Kernel.comap (κ₁ ^ gap) (fun z ↦ z (Fin.last m)) (by fun_prop)
    ((P x : Measure Ω).map (fun ω ↦ (prefixTuple ω, X sLast ω))) =
      ((P x : Measure Ω).map prefixTuple) ⊗ₘ stepKernel := by
  let hX : IsMarkovProcessRealization (fun n : ℕ ↦ κ₁ ^ n) P X := inferInstance
  let μ : Measure Ω := (P x : Measure Ω)
  let prefixTimes : Fin (m + 1) → ℕ := fun i ↦ times i.castSucc
  let prefixTuple : Ω → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
  let sPrev : ℕ := prefixTimes (Fin.last m)
  let sLast : ℕ := times (Fin.last (m + 1))
  let gap : ℕ := sLast - sPrev
  let prefixMeasure : Measure (Fin (m + 1) → E) := μ.map prefixTuple
  let stepKernel : Kernel (Fin (m + 1) → E) E :=
    Kernel.comap (κ₁ ^ gap) (fun z ↦ z (Fin.last m)) (by fun_prop)
  let realizedSplitMeasure : Measure ((Fin (m + 1) → E) × E) :=
    μ.map (fun ω ↦ (prefixTuple ω, X sLast ω))
  let productSplitMeasure : Measure ((Fin (m + 1) → E) × E) :=
    prefixMeasure ⊗ₘ stepKernel
  have hprefixTupleMeas : Measurable prefixTuple := by
    -- Proof comment: each prefix coordinate is one of the measurable process coordinates.
    exact measurable_historyTuple (X := X) (times := prefixTimes) hX.measurable_process
  have hlast :
      sPrev < sLast := by
    -- Proof comment: strict monotonicity of the tuple times forces the predecessor time to be
    -- strictly smaller than the last time.
    simpa [prefixTimes, sPrev, sLast] using htimes (Fin.castSucc_lt_last (Fin.last m))
  have hgap :
      gap + sPrev = sLast := by
    -- Proof comment: `gap` was defined as the difference between the last time and the
    -- predecessor time.
    simpa [gap] using Nat.sub_add_cancel hlast.le
  have hprefixLast :
      (fun z : Fin (m + 1) → E ↦ z (Fin.last m)) ∘ prefixTuple = X sPrev := by
    -- Proof comment: evaluating the prefix tuple at its terminal coordinate recovers the
    -- predecessor state itself.
    funext ω
    simp [Function.comp, prefixTuple, sPrev, prefixTimes]
  have hgenerated_le : generatedFiltrationSpace X sPrev ≤ ‹MeasurableSpace Ω› := by
    exact ProbabilityTheory.generatedFiltrationSpace_le_ambient X hX.measurable_process sPrev
  have hrealizedRect :
      ∀ (B : Set (Fin (m + 1) → E)) (hB : MeasurableSet B)
        (A : Set E) (hA : MeasurableSet A),
        realizedSplitMeasure (B ×ˢ A) =
          ∫⁻ z in B, stepKernel z A ∂prefixMeasure := by
    intro B hB A hA
    let prefixEvent : Set Ω := prefixTuple ⁻¹' B
    let lastEvent : Set Ω := X sLast ⁻¹' A
    have hprefixGenerated :
        MeasurableSet[generatedFiltrationSpace X sPrev] prefixEvent := by
      -- Proof comment: the prefix event is a measurable history event at time `sPrev`.
      simpa [prefixEvent, prefixTuple, prefixTimes, sPrev] using
        (prefixTuple_preimage_measurable_generatedFiltration
          (X := X) (times := times) htimes hB)
    have hprefixEventMeas : MeasurableSet prefixEvent := hgenerated_le prefixEvent hprefixGenerated
    have hlastEventMeas : MeasurableSet lastEvent := by
      simpa [lastEvent] using (hX.measurable_process sLast) hA
    have hmarkov :
        μ⟦lastEvent | generatedFiltrationSpace X sPrev⟧ =ᵐ[μ]
          fun ω ↦ ((κ₁ ^ gap) (X sPrev ω)).real A := by
      -- Proof comment: rewrite the last time as `gap + sPrev` and apply the realization-side
      -- Markov property at the predecessor time.
      simpa [μ, lastEvent, sPrev, sLast, hgap] using
        hX.markov_property x hA sPrev gap
    have hIndicatorInt :
        Integrable (Set.indicator lastEvent (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hlastEventMeas
    have hrect :
        μ.real (prefixEvent ∩ lastEvent) =
          ∫ ω in prefixEvent, ((κ₁ ^ gap) (X sPrev ω)).real A ∂μ := by
      -- Proof comment: integrate the conditional expectation over the measurable prefix event.
      calc
        μ.real (prefixEvent ∩ lastEvent)
            = ∫ ω in prefixEvent, (μ⟦lastEvent | generatedFiltrationSpace X sPrev⟧) ω ∂μ := by
                rw [MeasureTheory.setIntegral_condExp hgenerated_le hIndicatorInt hprefixGenerated,
                  ← MeasureTheory.integral_indicator hprefixEventMeas]
                simpa [lastEvent, Set.indicator_indicator, Set.inter_assoc,
                  Set.inter_left_comm, Set.inter_comm, smul_eq_mul] using
                  (MeasureTheory.integral_indicator_const (μ := μ) (1 : ℝ)
                    (hprefixEventMeas.inter hlastEventMeas)).symm
        _ = ∫ ω in prefixEvent, ((κ₁ ^ gap) (X sPrev ω)).real A ∂μ := by
              refine MeasureTheory.setIntegral_congr_ae hprefixEventMeas ?_
              filter_upwards [hmarkov] with ω hω _
              exact hω
    have hstepInt :
        Integrable (fun z : Fin (m + 1) → E ↦ (stepKernel z).real A) prefixMeasure := by
      -- Proof comment: a Markov-kernel row mass is integrable against the finite prefix law.
      simpa [stepKernel] using
        (ProbabilityTheory.Kernel.IsMarkovKernel.integrable
          (μ := prefixMeasure) (κ := stepKernel) hA)
    have hstepNonneg :
        0 ≤ᵐ[prefixMeasure] fun z : Fin (m + 1) → E ↦ (stepKernel z).real A := by
      exact Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg
    have hpush :
        ∫ z in B, (stepKernel z).real A ∂prefixMeasure =
          ∫ ω in prefixEvent, ((κ₁ ^ gap) (X sPrev ω)).real A ∂μ := by
      -- Proof comment: push the prefix-state integral back along the measurable prefix tuple.
      rw [← MeasureTheory.integral_indicator hB]
      change
        ∫ z, Set.indicator B (fun z : Fin (m + 1) → E ↦ (stepKernel z).real A) z
          ∂prefixMeasure =
            ∫ ω in prefixEvent, ((κ₁ ^ gap) (X sPrev ω)).real A ∂μ
      rw [MeasureTheory.integral_map hprefixTupleMeas.aemeasurable
        ((hstepInt.indicator hB).aestronglyMeasurable)]
      have hindicator :
          (fun ω ↦
            Set.indicator B (fun z : Fin (m + 1) → E ↦ (stepKernel z).real A) (prefixTuple ω)) =
            Set.indicator prefixEvent (fun ω ↦ ((κ₁ ^ gap) (X sPrev ω)).real A) := by
        funext ω
        by_cases hω : prefixTuple ω ∈ B
        · have hlastValue : prefixTuple ω (Fin.last m) = X sPrev ω := by
            simpa [Function.comp] using congrFun hprefixLast ω
          simp [prefixEvent, hω, stepKernel, hlastValue]
        · simp [prefixEvent, hω, stepKernel]
      rw [hindicator, MeasureTheory.integral_indicator hprefixEventMeas]
    have hproductRect :
        productSplitMeasure.real (B ×ˢ A) =
          ∫ z in B, (stepKernel z).real A ∂prefixMeasure := by
      have hlintegral :
          ∫⁻ z in B, stepKernel z A ∂prefixMeasure =
            ENNReal.ofReal (∫ z in B, ((stepKernel z).real A) ∂prefixMeasure) := by
        calc
          ∫⁻ z in B, stepKernel z A ∂prefixMeasure
              = ∫⁻ z in B, ENNReal.ofReal ((stepKernel z).real A) ∂prefixMeasure := by
                  refine lintegral_congr_ae ?_
                  filter_upwards with z
                  rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal]
                  exact measure_ne_top _ _
          _ = ENNReal.ofReal (∫ z in B, ((stepKernel z).real A) ∂prefixMeasure) := by
                symm
                exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
                  hstepInt.restrict
                  (ae_restrict_of_ae hstepNonneg)
      have hprodRect :
          productSplitMeasure (B ×ˢ A) =
            ∫⁻ z in B, stepKernel z A ∂prefixMeasure := by
        simpa [productSplitMeasure] using
          (Measure.compProd_apply_prod (μ := prefixMeasure) (κ := stepKernel) hB hA)
      calc
        productSplitMeasure.real (B ×ˢ A)
            = (∫⁻ z in B, stepKernel z A ∂prefixMeasure).toReal := by
                simpa [MeasureTheory.measureReal_def] using congrArg ENNReal.toReal hprodRect
        _ = ∫ z in B, ((stepKernel z).real A) ∂prefixMeasure := by
              rw [hlintegral, ENNReal.toReal_ofReal]
              exact integral_nonneg_of_ae (ae_restrict_of_ae hstepNonneg)
    have hrealizedRectReal :
        realizedSplitMeasure.real (B ×ˢ A) =
          ∫ z in B, (stepKernel z).real A ∂prefixMeasure := by
      -- Proof comment: identify the realized split rectangle with the corresponding history
      -- event intersection, then push the kernel integral through the prefix tuple.
      have hsplitMeas : Measurable (fun ω ↦ (prefixTuple ω, X sLast ω)) := by
        exact hprefixTupleMeas.prodMk (hX.measurable_process sLast)
      calc
        realizedSplitMeasure.real (B ×ˢ A)
            = μ.real (prefixEvent ∩ lastEvent) := by
                rw [MeasureTheory.map_measureReal_apply hsplitMeas (hB.prod hA)]
                congr
        _ = ∫ ω in prefixEvent, ((κ₁ ^ gap) (X sPrev ω)).real A ∂μ := hrect
        _ = ∫ z in B, (stepKernel z).real A ∂prefixMeasure := hpush.symm
    have hrectMeas :
        realizedSplitMeasure (B ×ˢ A) = productSplitMeasure (B ×ˢ A) := by
      exact
        (MeasureTheory.measureReal_eq_measureReal_iff
          (μ := realizedSplitMeasure) (ν := productSplitMeasure)).mp
          (hrealizedRectReal.trans hproductRect.symm)
    exact hrectMeas.trans <| by
      simpa [productSplitMeasure] using
        (Measure.compProd_apply_prod (μ := prefixMeasure) (κ := stepKernel) hB hA)
  have hrealizedProd :
      realizedSplitMeasure = productSplitMeasure := by
    refine Measure.ext_prod (μ := realizedSplitMeasure) (ν := productSplitMeasure) ?_
    intro B A hB hA
    rw [hrealizedRect B hB A hA]
    exact (Measure.compProd_apply_prod (μ := prefixMeasure) (κ := stepKernel) hB hA).symm
  -- Proof comment: the split tuple law is characterized uniquely by the product-measure rectangle
  -- formula, so the realized split law equals the explicit `compProd`.
  simpa [μ, prefixTimes, prefixTuple, sPrev, sLast, gap, prefixMeasure, stepKernel,
    realizedSplitMeasure, productSplitMeasure] using hrealizedProd

/-- After splitting a positive-length history into its prefix tuple and
terminal state, the rectangle mass is computed by the gap kernel applied to the prefix's last
state. -/
lemma orderedTupleLawSuccRect_eq_kernelPowIntegral
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ κ₁ ^ n) P X]
    (x : E) {m : ℕ} (times : Fin (m + 2) → ℕ) (htimes : StrictMono times)
    {B : Set (Fin (m + 1) → E)} (hB : MeasurableSet B)
    {A : Set E} (hA : MeasurableSet A) :
    let prefixTimes : Fin (m + 1) → ℕ := fun i ↦ times i.castSucc
    let prefixTuple : Ω → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
    let sPrev : ℕ := prefixTimes (Fin.last m)
    let sLast : ℕ := times (Fin.last (m + 1))
    let gap : ℕ := sLast - sPrev
    (((P x : Measure Ω).map (fun ω ↦ (prefixTuple ω, X sLast ω))).real (B ×ˢ A)) =
      ∫ z in B, ((κ₁ ^ gap) (z (Fin.last m))).real A ∂((P x : Measure Ω).map prefixTuple) := by
  let prefixTimes : Fin (m + 1) → ℕ := fun i ↦ times i.castSucc
  let prefixTuple : Ω → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
  let sPrev : ℕ := prefixTimes (Fin.last m)
  let sLast : ℕ := times (Fin.last (m + 1))
  let gap : ℕ := sLast - sPrev
  let prefixMeasure : Measure (Fin (m + 1) → E) := (P x : Measure Ω).map prefixTuple
  let stepKernel : Kernel (Fin (m + 1) → E) E :=
    Kernel.comap (κ₁ ^ gap) (fun z ↦ z (Fin.last m)) (by fun_prop)
  have hsplit :
      ((P x : Measure Ω).map (fun ω ↦ (prefixTuple ω, X sLast ω))) =
        prefixMeasure ⊗ₘ stepKernel := by
    -- Proof comment: first identify the full split law with the explicit product measure.
    simpa [prefixTimes, prefixTuple, sPrev, sLast, gap, prefixMeasure, stepKernel] using
      (orderedTupleLawSucc_eq_compProd_kernelPow
        (κ₁ := κ₁) (P := P) (X := X) x times htimes)
  have hstepInt :
      Integrable (fun z : Fin (m + 1) → E ↦ (stepKernel z).real A) prefixMeasure := by
    -- Proof comment: the gap kernel remains Markov after the `Kernel.comap`, so its row masses
    -- are integrable against the prefix law.
    simpa [stepKernel] using
      (ProbabilityTheory.Kernel.IsMarkovKernel.integrable
        (μ := prefixMeasure) (κ := stepKernel) hA)
  have hstepNonneg :
      0 ≤ᵐ[prefixMeasure] fun z : Fin (m + 1) → E ↦ (stepKernel z).real A := by
    exact Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg
  have hlintegral :
      ∫⁻ z in B, stepKernel z A ∂prefixMeasure =
        ENNReal.ofReal (∫ z in B, ((stepKernel z).real A) ∂prefixMeasure) := by
    calc
      ∫⁻ z in B, stepKernel z A ∂prefixMeasure
          = ∫⁻ z in B, ENNReal.ofReal ((stepKernel z).real A) ∂prefixMeasure := by
              refine lintegral_congr_ae ?_
              filter_upwards with z
              rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal]
              exact measure_ne_top _ _
      _ = ENNReal.ofReal (∫ z in B, ((stepKernel z).real A) ∂prefixMeasure) := by
            symm
            exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              hstepInt.restrict
              (ae_restrict_of_ae hstepNonneg)
  have hproductRect :
      (prefixMeasure ⊗ₘ stepKernel).real (B ×ˢ A) =
        ∫ z in B, ((stepKernel z).real A) ∂prefixMeasure := by
    have hprodRect :
        (prefixMeasure ⊗ₘ stepKernel) (B ×ˢ A) =
          ∫⁻ z in B, stepKernel z A ∂prefixMeasure := by
      simpa using (Measure.compProd_apply_prod (μ := prefixMeasure) (κ := stepKernel) hB hA)
    calc
      (prefixMeasure ⊗ₘ stepKernel).real (B ×ˢ A)
          = (∫⁻ z in B, stepKernel z A ∂prefixMeasure).toReal := by
              simpa [MeasureTheory.measureReal_def] using congrArg ENNReal.toReal hprodRect
      _ = ∫ z in B, ((stepKernel z).real A) ∂prefixMeasure := by
            rw [hlintegral, ENNReal.toReal_ofReal]
            exact integral_nonneg_of_ae (ae_restrict_of_ae hstepNonneg)
  -- Proof comment: evaluate the split law on a measurable rectangle and unfold the comapped gap
  -- kernel on the last prefix coordinate.
  calc
    (((P x : Measure Ω).map (fun ω ↦ (prefixTuple ω, X sLast ω))).real (B ×ˢ A))
        = (prefixMeasure ⊗ₘ stepKernel).real (B ×ˢ A) := by rw [hsplit]
    _ = ∫ z in B, ((stepKernel z).real A) ∂prefixMeasure := hproductRect
    _ = ∫ z in B, ((κ₁ ^ gap) (z (Fin.last m))).real A ∂((P x : Measure Ω).map prefixTuple) := by
          simp [prefixMeasure, stepKernel]

/-- Two discrete-time Markov-process realizations of the powers of the same kernel have equal
finite-dimensional distributions from the same starting state at all strictly increasing
finite sequences of times beginning at zero. -/
theorem finiteDimensionalDistribution_eq_of_same_oneStepKernel
    (κ₁ : Kernel E E) [IsMarkovKernel κ₁]
    {P : E → ProbabilityMeasure Ω} {Q : E → ProbabilityMeasure Ω'}
    {X : ℕ → Ω → E} {Y : ℕ → Ω' → E}
    [IsMarkovProcessRealization (fun n : ℕ ↦ κ₁ ^ n) P X]
    [IsMarkovProcessRealization (fun n : ℕ ↦ κ₁ ^ n) Q Y]
    (x : E) {n : ℕ} (times : Fin (n + 1) → ℕ)
    (h_zero : times 0 = 0) (htimes : StrictMono times) :
    (P x : Measure Ω).map (fun ω i ↦ X (times i) ω) =
      (Q x : Measure Ω').map (fun ω i ↦ Y (times i) ω) := by
  let hX : IsMarkovProcessRealization (fun n : ℕ ↦ κ₁ ^ n) P X := inferInstance
  let hY : IsMarkovProcessRealization (fun n : ℕ ↦ κ₁ ^ n) Q Y := inferInstance
  induction n with
  | zero =>
      let e : E → Fin 1 → E := (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ E)).symm
      have heMeas : Measurable e := by
        fun_prop
      have htupleX : (fun ω i ↦ X (times i) ω) = e ∘ X 0 := by
        funext ω i
        fin_cases i
        simp [e, h_zero]
      have htupleY : (fun ω i ↦ Y (times i) ω) = e ∘ Y 0 := by
        funext ω i
        fin_cases i
        simp [e, h_zero]
      -- Proof comment: the one-coordinate tuple law is just the time-zero marginal, and both
      -- realizations start from the same deterministic initial state.
      calc
        (P x : Measure Ω).map (fun ω i ↦ X (times i) ω)
            = ((P x : Measure Ω).map (X 0)).map e := by
                simpa [htupleX, Function.comp] using
                  (Measure.map_map heMeas (hX.measurable_process 0)
                    (μ := (P x : Measure Ω))).symm
        _ = (Measure.dirac x).map e := by
              rw [hX.initial_eq x]
        _ = ((Q x : Measure Ω').map (Y 0)).map e := by
              rw [hY.initial_eq x]
        _ = (Q x : Measure Ω').map (fun ω i ↦ Y (times i) ω) := by
              simpa [htupleY, Function.comp] using
                (Measure.map_map heMeas (hY.measurable_process 0)
                  (μ := (Q x : Measure Ω')))
  | succ m ih =>
      let prefixTimes : Fin (m + 1) → ℕ := fun i ↦ times i.castSucc
      let tupleX : Ω → Fin (m + 2) → E := fun ω i ↦ X (times i) ω
      let tupleY : Ω' → Fin (m + 2) → E := fun ω i ↦ Y (times i) ω
      let prefixTupleX : Ω → Fin (m + 1) → E := fun ω i ↦ X (prefixTimes i) ω
      let prefixTupleY : Ω' → Fin (m + 1) → E := fun ω i ↦ Y (prefixTimes i) ω
      let sPrev : ℕ := prefixTimes (Fin.last m)
      let sLast : ℕ := times (Fin.last (m + 1))
      let gap : ℕ := sLast - sPrev
      let stepKernel : Kernel (Fin (m + 1) → E) E :=
        Kernel.comap (κ₁ ^ gap) (fun z ↦ z (Fin.last m)) (by fun_prop)
      let splitTupleX : Ω → (Fin (m + 1) → E) × E := fun ω ↦ (prefixTupleX ω, X sLast ω)
      let splitTupleY : Ω' → (Fin (m + 1) → E) × E := fun ω ↦ (prefixTupleY ω, Y sLast ω)
      have hprefixZero : prefixTimes 0 = 0 := by
        simpa [prefixTimes] using h_zero
      have hprefixTimes : StrictMono prefixTimes := by
        intro i j hij
        exact htimes (by simpa using hij)
      have hprefixLaw :
          (P x : Measure Ω).map prefixTupleX =
            (Q x : Measure Ω').map prefixTupleY := by
        -- Proof comment: apply the induction hypothesis to the predecessor tuple.
        simpa [prefixTimes, prefixTupleX, prefixTupleY] using
          (ih (times := prefixTimes) hprefixZero hprefixTimes)
      have htupleXMeas : Measurable tupleX := by
        exact measurable_historyTuple (X := X) (times := times) hX.measurable_process
      have htupleYMeas : Measurable tupleY := by
        exact measurable_historyTuple (X := Y) (times := times) hY.measurable_process
      have hsplitTupleX :
          (succTupleEquiv (E := E) m) ∘ tupleX = splitTupleX := by
        funext ω
        calc
          ((succTupleEquiv (E := E) m) ∘ tupleX) ω
              = ((fun i ↦ tupleX ω i.castSucc), tupleX ω (Fin.last (m + 1))) := by
                  change (succTupleEquiv (E := E) m (tupleX ω)) =
                    ((fun i ↦ tupleX ω i.castSucc), tupleX ω (Fin.last (m + 1)))
                  exact succTupleEquiv_apply (E := E) m (tupleX ω)
          _ = splitTupleX ω := by
                simp [tupleX, splitTupleX, prefixTupleX, prefixTimes, sLast]
      have hsplitTupleY :
          (succTupleEquiv (E := E) m) ∘ tupleY = splitTupleY := by
        funext ω
        calc
          ((succTupleEquiv (E := E) m) ∘ tupleY) ω
              = ((fun i ↦ tupleY ω i.castSucc), tupleY ω (Fin.last (m + 1))) := by
                  change (succTupleEquiv (E := E) m (tupleY ω)) =
                    ((fun i ↦ tupleY ω i.castSucc), tupleY ω (Fin.last (m + 1)))
                  exact succTupleEquiv_apply (E := E) m (tupleY ω)
          _ = splitTupleY ω := by
                simp [tupleY, splitTupleY, prefixTupleY, prefixTimes, sLast]
      have hmapX :
          ((P x : Measure Ω).map tupleX).map (succTupleEquiv (E := E) m) =
            (P x : Measure Ω).map splitTupleX := by
        -- Proof comment: `succTupleEquiv` exactly splits the full successor tuple into its
        -- predecessor tuple and terminal coordinate.
        simpa [hsplitTupleX] using
          (Measure.map_map (succTupleEquiv (E := E) m).measurable htupleXMeas
            (μ := (P x : Measure Ω)))
      have hmapY :
          ((Q x : Measure Ω').map tupleY).map (succTupleEquiv (E := E) m) =
            (Q x : Measure Ω').map splitTupleY := by
        -- Proof comment: the same tuple splitting applies to the second realization.
        simpa [hsplitTupleY] using
          (Measure.map_map (succTupleEquiv (E := E) m).measurable htupleYMeas
            (μ := (Q x : Measure Ω')))
      have hsplitX :
          (P x : Measure Ω).map splitTupleX =
            ((P x : Measure Ω).map prefixTupleX) ⊗ₘ stepKernel := by
        -- Proof comment: the realization-side split law is the canonical `compProd` with the
        -- gap kernel row evaluated at the predecessor state.
        simpa [prefixTimes, prefixTupleX, sPrev, sLast, gap, stepKernel, splitTupleX] using
          (orderedTupleLawSucc_eq_compProd_kernelPow
            (κ₁ := κ₁) (P := P) (X := X) x times htimes)
      have hsplitY :
          (Q x : Measure Ω').map splitTupleY =
            ((Q x : Measure Ω').map prefixTupleY) ⊗ₘ stepKernel := by
        -- Proof comment: the same split law holds for the second realization because the gap
        -- kernel depends only on `κ₁` and the time tuple.
        simpa [prefixTimes, prefixTupleY, sPrev, sLast, gap, stepKernel, splitTupleY] using
          (orderedTupleLawSucc_eq_compProd_kernelPow
            (κ₁ := κ₁) (P := Q) (X := Y) x times htimes)
      have hsplitEq :
          ((P x : Measure Ω).map tupleX).map (succTupleEquiv (E := E) m) =
            ((Q x : Measure Ω').map tupleY).map (succTupleEquiv (E := E) m) := by
        -- In the split law, the induction hypothesis rewrites the prefix measure directly.
        calc
          ((P x : Measure Ω).map tupleX).map (succTupleEquiv (E := E) m)
              = (P x : Measure Ω).map splitTupleX := hmapX
          _ = ((P x : Measure Ω).map prefixTupleX) ⊗ₘ stepKernel := hsplitX
          _ = ((Q x : Measure Ω').map prefixTupleY) ⊗ₘ stepKernel := by
                rw [hprefixLaw]
          _ = (Q x : Measure Ω').map splitTupleY := hsplitY.symm
          _ = ((Q x : Measure Ω').map tupleY).map (succTupleEquiv (E := E) m) := hmapY.symm
      -- Proof comment: transport the common split law back through the inverse equivalence to
      -- recover equality of the original successor tuple laws.
      calc
        (P x : Measure Ω).map tupleX
            = (((P x : Measure Ω).map tupleX).map (succTupleEquiv (E := E) m)).map
                (succTupleEquiv (E := E) m).symm := by
                  symm
                  calc
                    (((P x : Measure Ω).map tupleX).map (succTupleEquiv (E := E) m)).map
                        (succTupleEquiv (E := E) m).symm
                        = ((P x : Measure Ω).map tupleX).map
                            ((succTupleEquiv (E := E) m).symm ∘ succTupleEquiv (E := E) m) := by
                              exact
                                (Measure.map_map
                                  (MeasurableEquiv.symm (succTupleEquiv (E := E) m)).measurable
                                  (succTupleEquiv (E := E) m).measurable
                                  (μ := (P x : Measure Ω).map tupleX))
                    _ = (P x : Measure Ω).map tupleX := by
                          simp
        _ = (((Q x : Measure Ω').map tupleY).map (succTupleEquiv (E := E) m)).map
              (succTupleEquiv (E := E) m).symm := by
                rw [hsplitEq]
        _ = (Q x : Measure Ω').map tupleY := by
              calc
                (((Q x : Measure Ω').map tupleY).map (succTupleEquiv (E := E) m)).map
                    (succTupleEquiv (E := E) m).symm
                    = ((Q x : Measure Ω').map tupleY).map
                        ((succTupleEquiv (E := E) m).symm ∘ succTupleEquiv (E := E) m) := by
                          exact
                            (Measure.map_map
                              (MeasurableEquiv.symm (succTupleEquiv (E := E) m)).measurable
                              (succTupleEquiv (E := E) m).measurable
                              (μ := (Q x : Measure Ω').map tupleY))
                _ = (Q x : Measure Ω').map tupleY := by
                      simp

end ProbabilityTheory
