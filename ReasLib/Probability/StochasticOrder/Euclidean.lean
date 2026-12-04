/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.StochasticOrder
public import ReasLib.Probability.Coupling
import ReasLib.Probability.Coupling.Finite
import ReasLib.Probability.StochasticOrder.Finite
import ReasLib.Probability.StochasticOrder.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Stochastic order and ordered couplings of real vectors

Strassen's theorem for the coordinatewise order on finite-dimensional real vectors
identifies stochastic domination with the existence of a coupling supported on
pairs `(x, y)` with `x ≤ y`. The construction discretizes the two laws with monotone
finite quantizers, couples the discretized laws, and uses weak compactness and
the closedness of the order relation to obtain an ordered coupling.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory

/-- A bounded measurable test function stays integrable after
precomposing with either coordinate projection of a product-valued probability measure. -/
private lemma integrable_compCoordinate_of_boundedRange {d : ℕ}
    (φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)))
    {f : (Fin d → ℝ) → ℝ} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_meas : Measurable f) :
    Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ f z.1)
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) ∧
      Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ f z.2)
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
  obtain ⟨C, hC⟩ := hf_bdd.subset_closedBall 0
  have hfst_mem_Icc :
      ∀ z : (Fin d → ℝ) × (Fin d → ℝ), f z.1 ∈ Set.Icc (-C) C := by
    intro z
    have hzBall : f z.1 ∈ Metric.closedBall (0 : ℝ) C := hC ⟨z.1, rfl⟩
    have hzAbs : |f z.1| ≤ C := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hzBall
    simpa [Set.mem_Icc, abs_le] using hzAbs
  have hsnd_mem_Icc :
      ∀ z : (Fin d → ℝ) × (Fin d → ℝ), f z.2 ∈ Set.Icc (-C) C := by
    intro z
    have hzBall : f z.2 ∈ Metric.closedBall (0 : ℝ) C := hC ⟨z.2, rfl⟩
    have hzAbs : |f z.2| ≤ C := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hzBall
    simpa [Set.mem_Icc, abs_le] using hzAbs
  constructor
  · -- Proof comment: bound the first-coordinate pullback inside a fixed compact interval.
    refine MeasureTheory.Integrable.of_mem_Icc (-C) C
      ((hf_meas.comp measurable_fst).aemeasurable) ?_
    exact Filter.Eventually.of_forall hfst_mem_Icc
  · -- Proof comment: the same boundedness argument applies to the second coordinate.
    refine MeasureTheory.Integrable.of_mem_Icc (-C) C
      ((hf_meas.comp measurable_snd).aemeasurable) ?_
    exact Filter.Eventually.of_forall hsnd_mem_Icc

/-- An ordered coupling forces the stochastic-order integral inequality
for every bounded measurable monotone test function. -/
lemma stochasticLE_of_isCoupling_of_aeOrdered {d : ℕ}
    {μ1 μ2 : ProbabilityMeasure (Fin d → ℝ)}
    {φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ))}
    (hCoupling : IsCoupling φ μ1 μ2)
    (hOrdered : ∀ᵐ z ∂(φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))), z.1 ≤ z.2) :
    StochasticLE μ1 μ2 := by
  intro f hf_mono hf_bdd hf_meas
  have hMarginals := (isCoupling_iff φ μ1 μ2).1 hCoupling
  rcases integrable_compCoordinate_of_boundedRange (φ := φ) hf_bdd hf_meas with
    ⟨hIntFst, hIntSnd⟩
  have hIntEqFst :
      ∫ x, f x ∂(μ1 : Measure (Fin d → ℝ)) =
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z.1
          ∂(φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
    -- Proof comment: rewrite the first marginal integral as an integral over the coupling.
    calc
      ∫ x, f x ∂(μ1 : Measure (Fin d → ℝ)) =
          ∫ x, f x
            ∂(((φ.map measurable_fst.aemeasurable :
              ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) := by
            simpa using
              congrArg
                (fun ν : ProbabilityMeasure (Fin d → ℝ) ↦
                  ∫ x, f x ∂(ν : Measure (Fin d → ℝ)))
                hMarginals.1.symm
      _ = ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z.1
            ∂(φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
            simpa using
              (MeasureTheory.integral_map
                (μ := (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))))
                measurable_fst.aemeasurable
                (f := f)
                hf_meas.aestronglyMeasurable)
  have hIntEqSnd :
      ∫ x, f x ∂(μ2 : Measure (Fin d → ℝ)) =
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z.2
          ∂(φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
    -- Proof comment: rewrite the second marginal integral as an integral over the same coupling.
    calc
      ∫ x, f x ∂(μ2 : Measure (Fin d → ℝ)) =
          ∫ x, f x
            ∂(((φ.map measurable_snd.aemeasurable :
              ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) := by
            simpa using
              congrArg
                (fun ν : ProbabilityMeasure (Fin d → ℝ) ↦
                  ∫ x, f x ∂(ν : Measure (Fin d → ℝ)))
                hMarginals.2.symm
      _ = ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z.2
            ∂(φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
            simpa using
              (MeasureTheory.integral_map
                (μ := (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))))
                measurable_snd.aemeasurable
                (f := f)
                hf_meas.aestronglyMeasurable)
  have hPointwise :
      (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ f z.1)
        ≤ᵐ[(φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))] fun z ↦ f z.2 := by
    -- Proof comment: push the almost-everywhere order support through monotonicity of `f`.
    filter_upwards [hOrdered] with z hz
    exact hf_mono hz
  calc
    ∫ x, f x ∂(μ1 : Measure (Fin d → ℝ)) =
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z.1
          ∂(φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := hIntEqFst
    _ ≤ ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z.2
          ∂(φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) :=
        MeasureTheory.integral_mono_ae hIntFst hIntSnd hPointwise
    _ = ∫ x, f x ∂(μ2 : Measure (Fin d → ℝ)) := hIntEqSnd.symm

/-- In dimension `0`, the product coupling is automatically supported
on the coordinatewise order relation because there are no coordinates to check. -/
private lemma existsOrderedCoupling_finZero
    (μ1 μ2 : ProbabilityMeasure (Fin 0 → ℝ)) :
    ∃ φ : ProbabilityMeasure ((Fin 0 → ℝ) × (Fin 0 → ℝ)),
      IsCoupling φ μ1 μ2 ∧
        (φ : Measure ((Fin 0 → ℝ) × (Fin 0 → ℝ))) {z | z.1 ≤ z.2} = 1 := by
  let φ : ProbabilityMeasure ((Fin 0 → ℝ) × (Fin 0 → ℝ)) := μ1.prod μ2
  refine ⟨φ, ?_, ?_⟩
  · -- Proof comment: the canonical product measure already has the required marginals.
    simpa [φ] using isCoupling_prod μ1 μ2
  have hOrderedSet :
      ({z | z.1 ≤ z.2} : Set ((Fin 0 → ℝ) × (Fin 0 → ℝ))) = Set.univ := by
    -- Proof comment: functions on `Fin 0` are automatically ordered because the coordinate
    -- comparison has no indices.
    ext z
    simp
  -- Proof comment: once the order event is all of space, its probability is `1`.
  have hUniv :
      ((φ : Measure ((Fin 0 → ℝ) × (Fin 0 → ℝ))) Set.univ) = 1 := by
    simp
  rw [hOrderedSet]
  exact hUniv

/-- An ordered-mass-one coupling immediately yields stochastic order. -/
lemma stochasticLE_of_isCoupling_of_orderedMassOne {d : ℕ}
    {μ1 μ2 : ProbabilityMeasure (Fin d → ℝ)}
    {φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ))}
    (hCoupling : IsCoupling φ μ1 μ2)
    (hOrderedMass :
      (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) {z | z.1 ≤ z.2} = 1) :
    StochasticLE μ1 μ2 := by
  -- Proof comment: turn the mass-one support statement into an almost-everywhere order statement
  -- and reuse the coupling-to-stochastic-order lemma already established above.
  exact stochasticLE_of_isCoupling_of_aeOrdered hCoupling
    ((ae_iff_prob_eq_one (μ := (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))))
      measurable_le).2 hOrderedMass)

/-- Clip the floor mesh `(n + 1)⁻¹ ℤ` to the bounded interval
`[-(n + 1), n + 1]`. This keeps the scalar quantizer monotone while making its image finite. -/
private def scalarClipFloorQuantizer (n : ℕ) : ℝ → ℝ :=
  let m : ℕ := n + 1
  fun x ↦
    ((max (-((m : ℤ) * m)) (min ((m : ℤ) * m) ⌊(m : ℝ) * x⌋) : ℤ) : ℝ) / m

/-- The clipped scalar floor quantizer is measurable. -/
private lemma measurable_scalarClipFloorQuantizer (n : ℕ) :
    Measurable (scalarClipFloorQuantizer n) := by
  let m : ℕ := n + 1
  have hfloor : Measurable fun x : ℝ ↦ (⌊(m : ℝ) * x⌋ : ℤ) :=
    Int.measurable_floor.comp (measurable_const.mul measurable_id)
  have hclip : Measurable fun x : ℝ ↦
      max (-((m : ℤ) * m)) (min ((m : ℤ) * m) (⌊(m : ℝ) * x⌋ : ℤ)) := by
    -- Proof comment: clamp the floor index between two fixed integer endpoints before casting.
    exact measurable_const.max (measurable_const.min hfloor)
  -- Proof comment: after clamping in the integer world, only the final cast and rescaling remain.
  simpa [scalarClipFloorQuantizer, m] using
    ((measurable_of_countable (fun k : ℤ ↦ (k : ℝ))).comp hclip).div_const m

/-- The clipped scalar floor quantizer is monotone. -/
private lemma scalarClipFloorQuantizer_monotone (n : ℕ) :
    Monotone (scalarClipFloorQuantizer n) := by
  let m : ℕ := n + 1
  intro x y hxy
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hfloor :
      (⌊(m : ℝ) * x⌋ : ℤ) ≤ ⌊(m : ℝ) * y⌋ := by
    exact Int.floor_mono (mul_le_mul_of_nonneg_left hxy hm_nonneg)
  have hclamp :
      max (-((m : ℤ) * m)) (min ((m : ℤ) * m) ⌊(m : ℝ) * x⌋) ≤
        max (-((m : ℤ) * m)) (min ((m : ℤ) * m) ⌊(m : ℝ) * y⌋) := by
    -- Proof comment: both the integer clamp and the final rescaling preserve the order.
    exact max_le_max le_rfl (min_le_min le_rfl hfloor)
  have hclamp_real :
      (((max (-((m : ℤ) * m)) (min ((m : ℤ) * m) ⌊(m : ℝ) * x⌋) : ℤ) : ℝ)) ≤
        (((max (-((m : ℤ) * m)) (min ((m : ℤ) * m) ⌊(m : ℝ) * y⌋) : ℤ) : ℝ)) := by
    exact_mod_cast hclamp
  simpa [scalarClipFloorQuantizer, m] using
    (div_le_div_of_nonneg_right hclamp_real hm_nonneg)

/-- The clipped scalar floor quantizer takes only finitely many values. -/
private lemma scalarClipFloorQuantizer_range_finite (n : ℕ) :
    (Set.range (scalarClipFloorQuantizer n)).Finite := by
  let m : ℕ := n + 1
  refine
    (Set.finite_Icc (-((m : ℤ) * m)) ((m : ℤ) * m)).image
      (fun k : ℤ ↦ (k : ℝ) / m) |>.subset ?_
  rintro y ⟨x, rfl⟩
  have hm_nonneg : 0 ≤ (m : ℤ) * m := by
    exact mul_nonneg (by exact_mod_cast Nat.zero_le m) (by exact_mod_cast Nat.zero_le m)
  refine ⟨max (-((m : ℤ) * m)) (min ((m : ℤ) * m) ⌊(m : ℝ) * x⌋), ?_, ?_⟩
  · -- Proof comment: the integer clamp lands in the explicit finite interval by construction.
    refine Set.mem_Icc.mpr ⟨le_max_left _ _, ?_⟩
    refine max_le_iff.mpr ⟨?_, min_le_left _ _⟩
    linarith
  · rfl

/-- Quantize each coordinate separately using the monotone clipped floor
quantizer. -/
private def coordGridQuantizer (d n : ℕ) : (Fin d → ℝ) → (Fin d → ℝ) :=
  fun x i ↦ scalarClipFloorQuantizer n (x i)

/-- The coordinatewise quantizer is measurable. -/
private lemma measurable_coordGridQuantizer (d n : ℕ) :
    Measurable (coordGridQuantizer d n) := by
  refine measurable_pi_lambda _ fun i ↦ ?_
  -- Proof comment: each coordinate is just the scalar quantizer applied after evaluation.
  exact (measurable_scalarClipFloorQuantizer n).comp
    (measurable_pi_apply i : Measurable (fun x : Fin d → ℝ ↦ x i))

/-- Coordinatewise quantization preserves the product order. -/
private lemma coordGridQuantizer_monotone (d n : ℕ) :
    Monotone (coordGridQuantizer d n) := by
  intro x y hxy i
  -- Proof comment: monotonicity reduces coordinatewise to the scalar clipped floor quantizer.
  exact scalarClipFloorQuantizer_monotone n (hxy i)

/-- The coordinatewise quantizer has finite image because each
coordinate has finite image. -/
private lemma coordGridQuantizer_range_finite (d n : ℕ) :
    (Set.range (coordGridQuantizer d n)).Finite := by
  let s : Fin d → Set ℝ := fun _ ↦ Set.range (scalarClipFloorQuantizer n)
  have hs : ∀ i, (s i).Finite := fun _ ↦ scalarClipFloorQuantizer_range_finite n
  refine (Set.Finite.pi hs).subset ?_
  rintro y ⟨x, rfl⟩
  simp [Set.mem_pi, s, coordGridQuantizer]

/-- The finite image of the coordinate quantizer, viewed as a subtype.
-/
private abbrev quantizedRange (d n : ℕ) : Set (Fin d → ℝ) :=
  Set.range (coordGridQuantizer d n)

/-- The coordinate quantizer can be viewed as a measurable map into its
finite image subtype. -/
private def quantizedRangeMap (d n : ℕ) (x : Fin d → ℝ) : quantizedRange d n :=
  ⟨coordGridQuantizer d n x, ⟨x, rfl⟩⟩

/-- The subtype-valued quantizer is measurable. -/
private lemma measurable_quantizedRangeMap (d n : ℕ) :
    Measurable (quantizedRangeMap d n) := by
  -- Proof comment: this is just the measurable quantizer together with the tautological proof
  -- that its values land in the declared range subtype.
  exact (measurable_coordGridQuantizer d n).subtype_mk
    (p := quantizedRange d n) (h := fun x : Fin d → ℝ ↦ ⟨x, rfl⟩)

/-- Forgetting the quantized-range subtype recovers the ambient
quantized pushforward law. -/
private lemma map_quantizedRangeLaw_val {d n : ℕ}
    (μ : ProbabilityMeasure (Fin d → ℝ)) :
    ((μ.map (measurable_quantizedRangeMap d n).aemeasurable).map
      measurable_subtype_coe.aemeasurable : ProbabilityMeasure (Fin d → ℝ)) =
      μ.map (measurable_coordGridQuantizer d n).aemeasurable := by
  -- Proof comment: after mapping into the range subtype, applying `Subtype.val` is literally the
  -- original coordinate quantizer again.
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map
    (measurable_subtype_coe : Measurable (Subtype.val : quantizedRange d n → Fin d → ℝ))
    (measurable_quantizedRangeMap d n)

/-- The indicator of an upper set is a monotone `{0,1}`-valued test
function. -/
private lemma monotone_indicator_one_of_isUpperSet {α : Type*} [Preorder α]
    {U : Set α} (hU : IsUpperSet U) :
    Monotone (U.indicator fun _ ↦ (1 : ℝ)) := by
  intro a b hab
  by_cases ha : a ∈ U
  · have hb : b ∈ U := hU hab ha
    simp [Set.indicator_of_mem, ha, hb]
  · have hnonneg : 0 ≤ U.indicator (fun _ ↦ (1 : ℝ)) b := by
      by_cases hb : b ∈ U
      · simp [Set.indicator_of_mem, hb]
      · simp [Set.indicator_of_notMem, hb]
    simpa [Set.indicator_of_notMem, ha] using hnonneg

/-- Stochastic order of the ambient quantized laws gives upper-set mass
inequalities on the finite quantized image subtype. -/
private lemma upperSetLE_of_stochasticLE_quantizedRange {d n : ℕ}
    {μ1 μ2 : ProbabilityMeasure (Fin d → ℝ)}
    (hStochastic :
      StochasticLE
        (μ1.map (measurable_coordGridQuantizer d n).aemeasurable)
        (μ2.map (measurable_coordGridQuantizer d n).aemeasurable)) :
    let s := quantizedRange d n
    let ν1 : ProbabilityMeasure s := μ1.map (measurable_quantizedRangeMap d n).aemeasurable
    let ν2 : ProbabilityMeasure s := μ2.map (measurable_quantizedRangeMap d n).aemeasurable
    ∀ U : Set s, IsUpperSet U → (ν1 : Measure s) U ≤ (ν2 : Measure s) U := by
  intro s ν1 ν2 U hU
  have hUFinite : U.Finite := by
    refine (Set.Finite.preimage
      (f := (Subtype.val : s → Fin d → ℝ)) Subtype.val_injective.injOn
      (coordGridQuantizer_range_finite d n)).subset ?_
    exact fun u _ ↦ u.property
  let A : Set (Fin d → ℝ) := {x | ∃ u : s, u ∈ U ∧ (u : Fin d → ℝ) ≤ x}
  have hA_upper : IsUpperSet A := by
    -- Proof comment: once `x` dominates some `u ∈ U`, every larger `y` still dominates that same
    -- witness, so the ambient extension stays upper.
    intro x y hxy hx
    rcases hx with ⟨u, huU, hux⟩
    exact ⟨u, huU, le_trans hux hxy⟩
  have hA_meas : MeasurableSet A := by
    -- Proof comment: because the quantized range subtype is finite, the ambient upper extension
    -- is a finite union of closed upper orthants.
    have hA_union :
        A = ⋃ u ∈ U, Set.Ici (u : Fin d → ℝ) := by
      ext x
      simp [A]
    rw [hA_union]
    exact hUFinite.measurableSet_biUnion fun _ _ ↦ isClosed_Ici.measurableSet
  let f : (Fin d → ℝ) → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hf_mono : Monotone f := by
    -- Proof comment: the upper-set extension was chosen exactly so that its indicator is a valid
    -- monotone stochastic-order test function.
    simpa [f] using monotone_indicator_one_of_isUpperSet hA_upper
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    have hsubset : Set.range f ⊆ ({0, 1} : Set ℝ) := by
      intro y hy
      rcases hy with ⟨x, rfl⟩
      by_cases hx : x ∈ A
      · simp [f, Set.indicator_of_mem, hx]
      · simp [f, Set.indicator_of_notMem, hx]
    exact (Set.toFinite ({0, 1} : Set ℝ)).isBounded.subset hsubset
  have hf_meas : Measurable f := by
    -- Proof comment: the indicator is measurable because the finite ambient upper extension is a
    -- measurable set.
    simpa [f] using measurable_const.indicator hA_meas
  have hIndicatorIneq := hStochastic hf_mono hf_bdd hf_meas
  have hpreimage :
      quantizedRangeMap d n ⁻¹' U = coordGridQuantizer d n ⁻¹' A := by
    -- Proof comment: on points in the quantized image, the ambient upper extension `A` records
    -- exactly the same membership information as the original subtype upper set `U`.
    ext x
    constructor
    · intro hx
      exact ⟨quantizedRangeMap d n x, hx, le_rfl⟩
    · intro hx
      rcases hx with ⟨u, huU, huqx⟩
      exact hU huqx huU
  have hApply1 :
      (ν1 : Measure s) U =
        (((μ1.map (measurable_coordGridQuantizer d n).aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) A := by
    -- Proof comment: the subtype-valued quantized law and the ambient quantized law see the same
    -- event once `U` is replaced by its ambient upper extension.
    calc
      (ν1 : Measure s) U = (μ1 : Measure (Fin d → ℝ)) ((quantizedRangeMap d n) ⁻¹' U) := by
        rw [show (ν1 : Measure s) = Measure.map (quantizedRangeMap d n)
          (μ1 : Measure (Fin d → ℝ)) by rfl]
        rw [Measure.map_apply (measurable_quantizedRangeMap d n) (hUFinite.measurableSet)]
      _ = (μ1 : Measure (Fin d → ℝ)) ((coordGridQuantizer d n) ⁻¹' A) := by rw [hpreimage]
      _ =
          (((μ1.map (measurable_coordGridQuantizer d n).aemeasurable :
              ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) A := by
            rw [show
              (((μ1.map (measurable_coordGridQuantizer d n).aemeasurable :
                  ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) =
                Measure.map (coordGridQuantizer d n) (μ1 : Measure (Fin d → ℝ)) by
              rfl]
            symm
            rw [Measure.map_apply (measurable_coordGridQuantizer d n) hA_meas]
  have hApply2 :
      (ν2 : Measure s) U =
        (((μ2.map (measurable_coordGridQuantizer d n).aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) A := by
    -- Proof comment: the same preimage computation identifies the second quantized law on `U`
    -- with the ambient upper-set event `A`.
    calc
      (ν2 : Measure s) U = (μ2 : Measure (Fin d → ℝ)) ((quantizedRangeMap d n) ⁻¹' U) := by
        rw [show (ν2 : Measure s) = Measure.map (quantizedRangeMap d n)
          (μ2 : Measure (Fin d → ℝ)) by rfl]
        rw [Measure.map_apply (measurable_quantizedRangeMap d n) (hUFinite.measurableSet)]
      _ = (μ2 : Measure (Fin d → ℝ)) ((coordGridQuantizer d n) ⁻¹' A) := by rw [hpreimage]
      _ =
          (((μ2.map (measurable_coordGridQuantizer d n).aemeasurable :
              ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) A := by
            rw [show
              (((μ2.map (measurable_coordGridQuantizer d n).aemeasurable :
                  ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) =
                Measure.map (coordGridQuantizer d n) (μ2 : Measure (Fin d → ℝ)) by
              rfl]
            symm
            rw [Measure.map_apply (measurable_coordGridQuantizer d n) hA_meas]
  have hIntegral1 :
      ∫ x, f x
        ∂(((μ1.map (measurable_coordGridQuantizer d n).aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) =
        ((((μ1.map (measurable_coordGridQuantizer d n).aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) A).toReal) := by
    -- Proof comment: the `{0,1}`-valued indicator integral is exactly the mass of the target
    -- event for the first quantized law.
    rw [show f = A.indicator (fun _ ↦ (1 : ℝ)) by rfl]
    rw [integral_indicator_const (μ := (((μ1.map (measurable_coordGridQuantizer d n).aemeasurable :
      ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)))) (1 : ℝ) hA_meas]
    simp [Measure.real_def]
  have hIntegral2 :
      ∫ x, f x
        ∂(((μ2.map (measurable_coordGridQuantizer d n).aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) =
        ((((μ2.map (measurable_coordGridQuantizer d n).aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) A).toReal) := by
    -- Proof comment: the second quantized law has the same indicator-mass identity.
    rw [show f = A.indicator (fun _ ↦ (1 : ℝ)) by rfl]
    rw [integral_indicator_const (μ := (((μ2.map (measurable_coordGridQuantizer d n).aemeasurable :
      ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)))) (1 : ℝ) hA_meas]
    simp [Measure.real_def]
  have hReal :
      ((ν1 : Measure s) U).toReal ≤ ((ν2 : Measure s) U).toReal := by
    calc
      ((ν1 : Measure s) U).toReal =
          ∫ x, f x
            ∂(((μ1.map (measurable_coordGridQuantizer d n).aemeasurable :
                ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) := by
              rw [hApply1]
              exact hIntegral1.symm
      _ ≤ ∫ x, f x
            ∂(((μ2.map (measurable_coordGridQuantizer d n).aemeasurable :
                ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) := hIndicatorIneq
      _ = ((ν2 : Measure s) U).toReal := by
            rw [hApply2]
            exact hIntegral2
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hReal

/-- Pushing both marginals forward through the coordinatewise quantizer
preserves stochastic order. -/
private lemma stochasticLE_map_coordGridQuantizer {d n : ℕ}
    {μ1 μ2 : ProbabilityMeasure (Fin d → ℝ)}
    (hStochastic : StochasticLE μ1 μ2) :
    StochasticLE
      (μ1.map (measurable_coordGridQuantizer d n).aemeasurable)
      (μ2.map (measurable_coordGridQuantizer d n).aemeasurable) := by
  intro f hf_mono hf_bdd hf_meas
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f (coordGridQuantizer d n x)
  have hg_mono : Monotone g := by
    intro x y hxy
    exact hf_mono (coordGridQuantizer_monotone d n hxy)
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    refine hf_bdd.subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨coordGridQuantizer d n x, rfl⟩
  have hg_meas : Measurable g := hf_meas.comp (measurable_coordGridQuantizer d n)
  have hineq := hStochastic (f := g) hg_mono hg_bdd hg_meas
  -- Proof comment: stochastic order for the quantized laws is just the original inequality
  -- applied to tests precomposed with the monotone quantizer.
  calc
    ∫ x, f x
        ∂(((μ1.map (measurable_coordGridQuantizer d n).aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) =
      ∫ x, g x ∂(μ1 : Measure (Fin d → ℝ)) := by
        simpa [g] using
          (MeasureTheory.integral_map
            (μ := (μ1 : Measure (Fin d → ℝ)))
            (measurable_coordGridQuantizer d n).aemeasurable
            (f := f)
            hf_meas.aestronglyMeasurable)
    _ ≤ ∫ x, g x ∂(μ2 : Measure (Fin d → ℝ)) := hineq
    _ =
      ∫ x, f x
        ∂(((μ2.map (measurable_coordGridQuantizer d n).aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) := by
        simpa [g] using
          (MeasureTheory.integral_map
            (μ := (μ2 : Measure (Fin d → ℝ)))
            (measurable_coordGridQuantizer d n).aemeasurable
            (f := f)
            hf_meas.aestronglyMeasurable).symm

/-- Forget the subtype coordinates of a pair by applying `Subtype.val`
to each component. -/
private def subtypeValPair {d : ℕ} {s : Set (Fin d → ℝ)} (z : s × s) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (z.1.1, z.2.1)

/-- The coordinatewise subtype-value pair map is measurable. -/
private lemma measurable_subtypeValPair {d : ℕ} {s : Set (Fin d → ℝ)} :
    Measurable (subtypeValPair (d := d) (s := s)) := by
  -- Proof comment: each coordinate is just `Subtype.val` composed with a product projection.
  exact (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)

/-- Pushing a coupling on a subtype product through `Subtype.val`
preserves the coupling equations for the ambient pushforward laws. -/
private lemma isCoupling_map_subtypeValPair {d : ℕ} {s : Set (Fin d → ℝ)}
    {μ1 μ2 : ProbabilityMeasure s}
    {ψ : ProbabilityMeasure (s × s)}
    (hCoupling : IsCoupling ψ μ1 μ2) :
    IsCoupling
      (ψ.map measurable_subtypeValPair.aemeasurable)
      (μ1.map measurable_subtype_coe.aemeasurable)
      (μ2.map measurable_subtype_coe.aemeasurable) := by
  rw [isCoupling_iff] at hCoupling ⊢
  rcases hCoupling with ⟨hfst, hsnd⟩
  constructor
  · -- Proof comment: rewrite the first marginal as a composed pushforward and then use the
    -- coupling identity on the subtype-valued first coordinate.
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.fst (Measure.map (subtypeValPair (d := d) (s := s))
      (ψ : Measure (s × s))) =
        (((μ1.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure (Fin d → ℝ)) :
          Measure (Fin d → ℝ)))
    rw [Measure.map_map measurable_fst measurable_subtypeValPair]
    calc
      Measure.map (fun z : s × s ↦ z.1.1) (ψ : Measure (s × s)) =
          Measure.map Subtype.val (Measure.map Prod.fst (ψ : Measure (s × s))) := by
            exact
              (Measure.map_map
                (μ := (ψ : Measure (s × s)))
                measurable_subtype_coe measurable_fst).symm
      _ = (((ψ.map measurable_fst.aemeasurable).map measurable_subtype_coe.aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) := by
            rfl
      _ = (((μ1.map measurable_subtype_coe.aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) := by
            rw [hfst]
  · -- Proof comment: the second marginal is the same computation with `Prod.snd`.
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.snd (Measure.map (subtypeValPair (d := d) (s := s))
      (ψ : Measure (s × s))) =
        (((μ2.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure (Fin d → ℝ)) :
          Measure (Fin d → ℝ)))
    rw [Measure.map_map measurable_snd measurable_subtypeValPair]
    calc
      Measure.map (fun z : s × s ↦ z.2.1) (ψ : Measure (s × s)) =
          Measure.map Subtype.val (Measure.map Prod.snd (ψ : Measure (s × s))) := by
            exact
              (Measure.map_map
                (μ := (ψ : Measure (s × s)))
                measurable_subtype_coe measurable_snd).symm
      _ = (((ψ.map measurable_snd.aemeasurable).map measurable_subtype_coe.aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) := by
            rfl
      _ = (((μ2.map measurable_subtype_coe.aemeasurable :
            ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))) := by
            rw [hsnd]

/-- Forgetting subtype coordinates preserves full mass on the ordered
support event. -/
private lemma orderedMassOne_map_subtypeValPair {d : ℕ} {s : Set (Fin d → ℝ)}
    {ψ : ProbabilityMeasure (s × s)}
    (hOrdered :
      (ψ : Measure (s × s)) {z | z.1 ≤ z.2} = 1) :
    (((ψ.map measurable_subtypeValPair.aemeasurable :
        ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ))) :
          Measure ((Fin d → ℝ) × (Fin d → ℝ)))
      ({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
        Set ((Fin d → ℝ) × (Fin d → ℝ)))) = 1 := by
  have hpreimage :
      subtypeValPair (d := d) (s := s) ⁻¹'
          ({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
            Set ((Fin d → ℝ) × (Fin d → ℝ))) =
        ({z : s × s | z.1 ≤ z.2} : Set (s × s)) := by
    -- Proof comment: the subtype order is definitionally the ambient coordinatewise order.
    ext z
    simp [subtypeValPair]
  -- Proof comment: evaluate the mapped measure on the ambient ordered set and rewrite the
  -- corresponding preimage inside the subtype product.
  rw [show
      (((ψ.map measurable_subtypeValPair.aemeasurable :
          ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ))) : Measure _)
        ({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
          Set ((Fin d → ℝ) × (Fin d → ℝ)))) =
        Measure.map (subtypeValPair (d := d) (s := s)) (ψ : Measure (s × s))
          ({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
            Set ((Fin d → ℝ) × (Fin d → ℝ))) by
      rfl]
  rw [Measure.map_apply_of_aemeasurable measurable_subtypeValPair.aemeasurable
    (measurableSet_le' (α := Fin d → ℝ)), hpreimage, hOrdered]

/-- A coupling of the quantized subtype laws can be lifted through the
quantizer fibers to an exact coupling of the original laws, while preserving full mass on the
quantized order event. -/
private lemma existsExactCoupling_of_quantizedCoupling {d n : ℕ}
    {μ1 μ2 : ProbabilityMeasure (Fin d → ℝ)}
    {ψ : ProbabilityMeasure ((quantizedRange d n) × (quantizedRange d n))}
    (hCoupling :
      IsCoupling ψ
        (μ1.map (measurable_quantizedRangeMap d n).aemeasurable)
        (μ2.map (measurable_quantizedRangeMap d n).aemeasurable))
    (hOrdered :
      (ψ : Measure ((quantizedRange d n) × (quantizedRange d n))) {z | z.1 ≤ z.2} = 1) :
    ∃ φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)),
      IsCoupling φ μ1 μ2 ∧
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
          {z | coordGridQuantizer d n z.1 ≤ coordGridQuantizer d n z.2} = 1 := by
  classical
  -- Local instance justification (proof-local temporary data): these finite sums enumerate the actual quantizer range.
  letI : Fintype (quantizedRange d n) := (coordGridQuantizer_range_finite d n).fintype
  let Λμ : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
    liftedMapCoupling μ1 μ2 (quantizedRangeMap d n) ψ
  have hfst :
      Measure.map Prod.fst Λμ = (μ1 : Measure (Fin d → ℝ)) := by
    -- Proof comment: the fiber lift recovers the first marginal of the ambient law.
    simpa [Λμ] using
      liftedMapCoupling_fst_eq
        (P := μ1) (Q := μ2) (ρ := quantizedRangeMap d n)
        (hρmeas := measurable_quantizedRangeMap d n) hCoupling
  have hsnd :
      Measure.map Prod.snd Λμ = (μ2 : Measure (Fin d → ℝ)) := by
    -- Proof comment: the same lifting package gives the second marginal.
    simpa [Λμ] using
      liftedMapCoupling_snd_eq
        (P := μ1) (Q := μ2) (ρ := quantizedRangeMap d n)
        (hρmeas := measurable_quantizedRangeMap d n) hCoupling
  have hprob : IsProbabilityMeasure Λμ := by
    refine ⟨?_⟩
    have hfstUniv :
        (Measure.map Prod.fst Λμ) Set.univ = ((μ1 : Measure (Fin d → ℝ)) Set.univ) := by
      exact congrArg (fun m : Measure (Fin d → ℝ) ↦ m Set.univ) hfst
    rw [Measure.map_apply measurable_fst (by simp : MeasurableSet (Set.univ : Set (Fin d → ℝ)))]
      at hfstUniv
    simpa using hfstUniv
  let φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)) := ⟨Λμ, hprob⟩
  have hCouplingAmbient : IsCoupling φ μ1 μ2 := by
    constructor
    · simpa [φ, Λμ, Measure.fst] using hfst
    · simpa [φ, Λμ, Measure.snd] using hsnd
  have hpairMap :
      Measure.map
          (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
            (quantizedRangeMap d n z.1, quantizedRangeMap d n z.2))
          (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) =
        (ψ : Measure ((quantizedRange d n) × (quantizedRange d n))) := by
    -- Proof comment: pushing the lifted ambient coupling back through the quantizer pair map
    -- recovers the original finite coupling `ψ`.
    simpa [φ, Λμ] using
      liftedMapCoupling_map_representatives_eq
        (P := μ1) (Q := μ2) (ρ := quantizedRangeMap d n)
        (hρmeas := measurable_quantizedRangeMap d n) hCoupling
  have hpairMeas :
      Measurable
        (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
          (quantizedRangeMap d n z.1, quantizedRangeMap d n z.2)) := by
    -- Proof comment: the quantizer pair map is measurable coordinatewise.
    exact ((measurable_quantizedRangeMap d n).comp measurable_fst).prodMk
      ((measurable_quantizedRangeMap d n).comp measurable_snd)
  have hpreimage :
      (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
          (quantizedRangeMap d n z.1, quantizedRangeMap d n z.2)) ⁻¹'
        ({z : (quantizedRange d n) × (quantizedRange d n) | z.1 ≤ z.2} :
          Set ((quantizedRange d n) × (quantizedRange d n))) =
        ({z : (Fin d → ℝ) × (Fin d → ℝ) |
            coordGridQuantizer d n z.1 ≤ coordGridQuantizer d n z.2} :
          Set ((Fin d → ℝ) × (Fin d → ℝ))) := by
    -- Proof comment: the subtype order event pulls back exactly to the ambient quantized-order
    -- event because `quantizedRangeMap` stores the quantizer value as its subtype coercion.
    ext z
    simp [quantizedRangeMap]
  refine ⟨φ, hCouplingAmbient, ?_⟩
  -- Proof comment: evaluate the recovered pushforward identity on the subtype order event and
  -- rewrite its preimage as the ambient quantized-order event.
  calc
    (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
        {z | coordGridQuantizer d n z.1 ≤ coordGridQuantizer d n z.2} =
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
          ((fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
              (quantizedRangeMap d n z.1, quantizedRangeMap d n z.2)) ⁻¹'
            ({z : (quantizedRange d n) × (quantizedRange d n) | z.1 ≤ z.2} :
              Set ((quantizedRange d n) × (quantizedRange d n)))) := by
            rw [hpreimage]
    _ =
        Measure.map
          (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
            (quantizedRangeMap d n z.1, quantizedRangeMap d n z.2))
          (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
          ({z : (quantizedRange d n) × (quantizedRange d n) | z.1 ≤ z.2} :
            Set ((quantizedRange d n) × (quantizedRange d n))) := by
              symm
              rw [Measure.map_apply hpairMeas ((Set.toFinite _).measurableSet)]
    _ = (ψ : Measure ((quantizedRange d n) × (quantizedRange d n)))
          ({z : (quantizedRange d n) × (quantizedRange d n) | z.1 ≤ z.2} :
            Set ((quantizedRange d n) × (quantizedRange d n))) := by
              rw [hpairMap]
    _ = 1 := hOrdered

/-- Any coupling puts at most the sum of the marginal tail masses
outside a product set `K × K`. -/
private lemma measure_prodCompl_le_of_isCoupling
    {E : Type*} [MeasurableSpace E]
    {φ : ProbabilityMeasure (E × E)} {μ1 μ2 : ProbabilityMeasure E}
    (hCoupling : IsCoupling φ μ1 μ2) {K : Set E} (hK : MeasurableSet K) :
    (φ : Measure (E × E)) ((K ×ˢ K)ᶜ) ≤
      (μ1 : Measure E) Kᶜ + (μ2 : Measure E) Kᶜ := by
  have hfst :
      (φ : Measure (E × E)).fst = (μ1 : Measure E) := hCoupling.1
  have hsnd :
      (φ : Measure (E × E)).snd = (μ2 : Measure E) := hCoupling.2
  have hcompl :
      ((K ×ˢ K : Set (E × E))ᶜ) =
        (Prod.fst ⁻¹' Kᶜ) ∪ (Prod.snd ⁻¹' Kᶜ) := by
    -- Proof comment: leaving the product box means failing the `K`-condition in at least one
    -- coordinate.
    ext z
    by_cases hz1 : z.1 ∈ K <;> by_cases hz2 : z.2 ∈ K <;> simp [hz1, hz2]
  have hfstApply :
      (φ : Measure (E × E)) (Prod.fst ⁻¹' Kᶜ) = (μ1 : Measure E) Kᶜ := by
    -- Proof comment: the first-coordinate tail is exactly the first marginal tail.
    calc
      (φ : Measure (E × E)) (Prod.fst ⁻¹' Kᶜ) = (φ : Measure (E × E)).fst Kᶜ := by
        rw [Measure.fst_apply hK.compl]
      _ = (μ1 : Measure E) Kᶜ := by rw [hfst]
  have hsndApply :
      (φ : Measure (E × E)) (Prod.snd ⁻¹' Kᶜ) = (μ2 : Measure E) Kᶜ := by
    -- Proof comment: the second-coordinate tail is handled by the second marginal in the same
    -- way.
    calc
      (φ : Measure (E × E)) (Prod.snd ⁻¹' Kᶜ) = (φ : Measure (E × E)).snd Kᶜ := by
        rw [Measure.snd_apply hK.compl]
      _ = (μ2 : Measure E) Kᶜ := by rw [hsnd]
  calc
    (φ : Measure (E × E)) ((K ×ˢ K)ᶜ) =
        (φ : Measure (E × E)) ((Prod.fst ⁻¹' Kᶜ) ∪ (Prod.snd ⁻¹' Kᶜ)) := by
          rw [hcompl]
    _ ≤ (φ : Measure (E × E)) (Prod.fst ⁻¹' Kᶜ) +
          (φ : Measure (E × E)) (Prod.snd ⁻¹' Kᶜ) :=
        measure_union_le _ _
    _ = (μ1 : Measure E) Kᶜ + (μ2 : Measure E) Kᶜ := by
          rw [hfstApply, hsndApply]

/-- Read a `Fin 1 → ℝ` vector through its unique coordinate. -/
private def fin1Real (z : Fin 1 → ℝ) : ℝ :=
  z 0

/-- Regard a real number as a constant `Fin 1 → ℝ` vector. -/
private def realToFin1 (x : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ x

/-- Evaluating the constant `Fin 1 → ℝ` vector at the unique coordinate
recovers the original real number. -/
private lemma fin1Real_realToFin1 (x : ℝ) :
    fin1Real (realToFin1 x) = x := by
  rfl

/-- A `Fin 1 → ℝ` vector is determined by its unique coordinate. -/
private lemma realToFin1_fin1Real (z : Fin 1 → ℝ) :
    realToFin1 (fin1Real z) = z := by
  -- Proof comment: `Fin 1` has only one coordinate, so the constant tuple built from that
  -- coordinate agrees with the original vector.
  funext i
  fin_cases i
  rfl

/-- The unique-coordinate evaluation on `Fin 1 → ℝ` is measurable. -/
private lemma measurable_fin1Real :
    Measurable fin1Real := by
  exact measurable_pi_apply (0 : Fin 1)

/-- The constant-vector embedding of `ℝ` into `Fin 1 → ℝ` is
measurable. -/
private lemma measurable_realToFin1 :
    Measurable realToFin1 := by
  -- Proof comment: the single coordinate of the constant vector is just the identity map on `ℝ`.
  exact measurable_pi_lambda _ (fun _ ↦ (measurable_id : Measurable (id : ℝ → ℝ)))

/-- Pushing a `Fin 1 → ℝ` law along its unique coordinate gives the
corresponding real-valued law. -/
private abbrev fin1RealLaw (μ : ProbabilityMeasure (Fin 1 → ℝ)) :
    ProbabilityMeasure ℝ :=
  μ.map measurable_fin1Real.aemeasurable

/-- Transporting the pushed-forward real law back along the constant
embedding recovers the original `Fin 1 → ℝ` law. -/
private lemma map_realToFin1_fin1RealLaw (μ : ProbabilityMeasure (Fin 1 → ℝ)) :
    (fin1RealLaw μ).map measurable_realToFin1.aemeasurable = μ := by
  -- Proof comment: the back-transport cancels the unique-coordinate projection pointwise.
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map realToFin1 (Measure.map fin1Real (μ : Measure (Fin 1 → ℝ))) =
    (μ : Measure (Fin 1 → ℝ))
  rw [Measure.map_map measurable_realToFin1 measurable_fin1Real]
  calc
    Measure.map (realToFin1 ∘ fin1Real) (μ : Measure (Fin 1 → ℝ)) =
        Measure.map (fun z : Fin 1 → ℝ ↦ z) (μ : Measure (Fin 1 → ℝ)) := by
          exact Measure.map_congr (Filter.Eventually.of_forall realToFin1_fin1Real)
    _ = (μ : Measure (Fin 1 → ℝ)) := by
          simp

/-- Embed each real coordinate of a pair as a constant vector on `Fin 1`. -/
private def realPairToFin1Pair (z : ℝ × ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (realToFin1 z.1, realToFin1 z.2)

/-- The coordinatewise back-transport on `ℝ × ℝ` is measurable. -/
private lemma measurable_realPairToFin1Pair :
    Measurable realPairToFin1Pair := by
  -- Proof comment: both coordinates are measurable copies of `realToFin1`.
  exact (measurable_realToFin1.comp measurable_fst).prodMk
    (measurable_realToFin1.comp measurable_snd)

/-- Transporting a real coupling through `realPairToFin1Pair` gives a
coupling of the original `Fin 1 → ℝ` marginals. -/
private lemma isCoupling_map_realPairToFin1Pair
    {μ1 μ2 : ProbabilityMeasure (Fin 1 → ℝ)}
    {ψ : ProbabilityMeasure (ℝ × ℝ)}
    (hCoupling : IsCoupling ψ (fin1RealLaw μ1) (fin1RealLaw μ2)) :
    IsCoupling (ψ.map measurable_realPairToFin1Pair.aemeasurable) μ1 μ2 := by
  rw [isCoupling_iff] at hCoupling ⊢
  rcases hCoupling with ⟨hfst, hsnd⟩
  constructor
  · -- Proof comment: rewrite the first marginal as a composed pushforward and cancel the
    -- coordinate projection against the back-transport.
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.fst (Measure.map realPairToFin1Pair (ψ : Measure (ℝ × ℝ))) =
      (μ1 : Measure (Fin 1 → ℝ))
    rw [Measure.map_map measurable_fst measurable_realPairToFin1Pair]
    calc
      Measure.map (fun z : ℝ × ℝ ↦ realToFin1 z.1) (ψ : Measure (ℝ × ℝ)) =
          Measure.map realToFin1 (Measure.map Prod.fst (ψ : Measure (ℝ × ℝ))) := by
            exact
              (Measure.map_map
                (μ := (ψ : Measure (ℝ × ℝ)))
                measurable_realToFin1 measurable_fst).symm
      _ = (((ψ.map measurable_fst.aemeasurable).map measurable_realToFin1.aemeasurable :
            ProbabilityMeasure (Fin 1 → ℝ)) : Measure (Fin 1 → ℝ)) := by
            rfl
      _ = (((fin1RealLaw μ1).map measurable_realToFin1.aemeasurable :
            ProbabilityMeasure (Fin 1 → ℝ)) : Measure (Fin 1 → ℝ)) := by
            rw [hfst]
      _ = (μ1 : Measure (Fin 1 → ℝ)) := by
            simpa using congrArg
              (fun ν : ProbabilityMeasure (Fin 1 → ℝ) ↦ (ν : Measure (Fin 1 → ℝ)))
              (map_realToFin1_fin1RealLaw μ1)
  · -- Proof comment: the second marginal is identical after swapping `Prod.fst` for `Prod.snd`.
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.snd (Measure.map realPairToFin1Pair (ψ : Measure (ℝ × ℝ))) =
      (μ2 : Measure (Fin 1 → ℝ))
    rw [Measure.map_map measurable_snd measurable_realPairToFin1Pair]
    calc
      Measure.map (fun z : ℝ × ℝ ↦ realToFin1 z.2) (ψ : Measure (ℝ × ℝ)) =
          Measure.map realToFin1 (Measure.map Prod.snd (ψ : Measure (ℝ × ℝ))) := by
            exact
              (Measure.map_map
                (μ := (ψ : Measure (ℝ × ℝ)))
                measurable_realToFin1 measurable_snd).symm
      _ = (((ψ.map measurable_snd.aemeasurable).map measurable_realToFin1.aemeasurable :
            ProbabilityMeasure (Fin 1 → ℝ)) : Measure (Fin 1 → ℝ)) := by
            rfl
      _ = (((fin1RealLaw μ2).map measurable_realToFin1.aemeasurable :
            ProbabilityMeasure (Fin 1 → ℝ)) : Measure (Fin 1 → ℝ)) := by
            rw [hsnd]
      _ = (μ2 : Measure (Fin 1 → ℝ)) := by
            simpa using congrArg
              (fun ν : ProbabilityMeasure (Fin 1 → ℝ) ↦ (ν : Measure (Fin 1 → ℝ)))
              (map_realToFin1_fin1RealLaw μ2)

/-- The coordinatewise back-transport on `ℝ × ℝ` preserves the ordered
support event. -/
private lemma orderedMassOne_map_realPairToFin1Pair
    {ψ : ProbabilityMeasure (ℝ × ℝ)}
    (hOrdered :
      (ψ : Measure (ℝ × ℝ)) {z | z.1 ≤ z.2} = 1) :
    (((ψ.map measurable_realPairToFin1Pair.aemeasurable :
        ProbabilityMeasure ((Fin 1 → ℝ) × (Fin 1 → ℝ))) :
          Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)))
      ({z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | z.1 ≤ z.2} :
        Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)))) = 1 := by
  have hpreimage :
      realPairToFin1Pair ⁻¹' ({z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | z.1 ≤ z.2} :
        Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))) =
        ({z : ℝ × ℝ | z.1 ≤ z.2} : Set (ℝ × ℝ)) := by
    -- Proof comment: in dimension `1`, coordinatewise comparison is just scalar comparison.
    ext z
    simp [realPairToFin1Pair, realToFin1, Pi.le_def]
  -- Proof comment: evaluate the mapped measure on the ordered event and rewrite the preimage.
  rw [show
      (((ψ.map measurable_realPairToFin1Pair.aemeasurable :
          ProbabilityMeasure ((Fin 1 → ℝ) × (Fin 1 → ℝ))) : Measure _)
        ({z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | z.1 ≤ z.2} :
          Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)))) =
        Measure.map realPairToFin1Pair (ψ : Measure (ℝ × ℝ))
          ({z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | z.1 ≤ z.2} :
            Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))) by
      rfl]
  rw [Measure.map_apply_of_aemeasurable measurable_realPairToFin1Pair.aemeasurable
    (measurableSet_le' (α := Fin 1 → ℝ)), hpreimage, hOrdered]

/-- The unique-coordinate map sends an open upper tail on `ℝ` back to
the corresponding upper set in `Fin 1 → ℝ`. -/
private lemma preimage_fin1Real_Ioi (x : ℝ) :
    fin1Real ⁻¹' Set.Ioi x = Set.Ioi (realToFin1 x) := by
  -- Proof comment: in dimension `1`, strict coordinatewise comparison is just the strict order on
  -- the unique coordinate.
  ext z
  change z 0 > x ↔ realToFin1 x < z
  constructor
  · intro hz
    constructor
    · intro i
      fin_cases i
      exact le_of_lt hz
    · intro hzle
      have hz0 : z 0 ≤ x := by
        simpa [realToFin1] using hzle 0
      exact not_le_of_gt hz hz0
  · intro hz
    have hz0_le : x ≤ z 0 := by
      simpa [realToFin1] using hz.1 0
    have hz0_not_le : ¬ z 0 ≤ x := by
      intro hz0
      exact hz.2 (by
        intro i
        fin_cases i
        simpa [realToFin1] using hz0)
    exact lt_of_not_ge hz0_not_le

/-- The unique-coordinate map sends a closed lower tail on `ℝ` back to
the corresponding lower set in `Fin 1 → ℝ`. -/
private lemma preimage_fin1Real_Iic (x : ℝ) :
    fin1Real ⁻¹' Set.Iic x = Set.Iic (realToFin1 x) := by
  -- Proof comment: the same one-coordinate identification transports the lower-orthant event.
  ext z
  change z 0 ≤ x ↔ z ≤ realToFin1 x
  constructor
  · intro hz i
    fin_cases i
    simpa [realToFin1] using hz
  · intro hz
    simpa [fin1Real, realToFin1] using hz 0

/-- The pushed-forward real law assigns the same mass to `Ioi x`
as the original `Fin 1 → ℝ` law assigns to the corresponding upper set. -/
private lemma fin1RealLaw_apply_Ioi (μ : ProbabilityMeasure (Fin 1 → ℝ)) (x : ℝ) :
    fin1RealLaw μ (Set.Ioi x) =
      μ (Set.Ioi (realToFin1 x)) := by
  -- Proof comment: `fin1RealLaw μ` is a pushforward along `fin1Real`, so tail masses are related
  -- by the corresponding preimage formula.
  simpa [fin1RealLaw, preimage_fin1Real_Ioi] using
    (ProbabilityMeasure.map_apply
      (ν := μ) measurable_fin1Real.aemeasurable
      (A := Set.Ioi x) measurableSet_Ioi)

/-- The pushed-forward real law assigns the same mass to `Iic x`
as the original `Fin 1 → ℝ` law assigns to the corresponding lower set. -/
private lemma fin1RealLaw_apply_Iic (μ : ProbabilityMeasure (Fin 1 → ℝ)) (x : ℝ) :
    fin1RealLaw μ (Set.Iic x) =
      μ (Set.Iic (realToFin1 x)) := by
  -- Proof comment: this is the lower-tail analogue of the preceding pushforward identity.
  simpa [fin1RealLaw, preimage_fin1Real_Iic] using
    (ProbabilityMeasure.map_apply
      (ν := μ) measurable_fin1Real.aemeasurable
      (A := Set.Iic x) measurableSet_Iic)

/-- In dimension `1`, stochastic order compares all open upper tails of
the pushed-forward real laws. -/
private lemma measure_Ioi_le_of_stochasticLE_finOne
    {μ1 μ2 : ProbabilityMeasure (Fin 1 → ℝ)}
    (hStochastic : StochasticLE μ1 μ2) (x : ℝ) :
    fin1RealLaw μ1 (Set.Ioi x) ≤ fin1RealLaw μ2 (Set.Ioi x) := by
  let s : Set (Fin 1 → ℝ) := Set.Ioi (realToFin1 x)
  let tailIndicator : (Fin 1 → ℝ) → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hs_meas : MeasurableSet s := by
    dsimp [s]
    rw [← preimage_fin1Real_Ioi]
    exact measurable_fin1Real measurableSet_Ioi
  have hmono : Monotone tailIndicator := by
    -- Proof comment: `tailIndicator` is the indicator of an upper set, so once it is `1` at one
    -- point it stays `1` above that point.
    intro a b hab
    by_cases ha : a ∈ s
    · have hb : b ∈ s := by
        exact lt_of_lt_of_le ha hab
      simp [tailIndicator, s, ha, hb]
    · have hta : tailIndicator a = 0 := by simp [tailIndicator, s, ha]
      have htb_nonneg : 0 ≤ tailIndicator b := by
        by_cases hb : b ∈ s
        · simp [tailIndicator, s, hb]
        · simp [tailIndicator, s, hb]
      rw [hta]
      exact htb_nonneg
  have hbdd : Bornology.IsBounded (Set.range tailIndicator) := by
    have hsubset : Set.range tailIndicator ⊆ ({0, 1} : Set ℝ) := by
      intro y hy
      rcases hy with ⟨z, rfl⟩
      by_cases hz : z ∈ s
      · simp [tailIndicator, s, hz]
      · simp [tailIndicator, s, hz]
    exact (Set.toFinite {0, 1}).isBounded.subset hsubset
  have hmeas : Measurable tailIndicator := by
    -- Proof comment: the indicator is measurable because `s = Set.Ioi _` is measurable.
    simpa [tailIndicator, s] using measurable_const.indicator hs_meas
  have hIntegral :=
    hStochastic hmono hbdd hmeas
  -- Proof comment: the indicator integrals are exactly the corresponding upper-tail masses.
  rw [integral_indicator_const (μ := (μ1 : Measure (Fin 1 → ℝ))) (1 : ℝ) hs_meas,
    integral_indicator_const (μ := (μ2 : Measure (Fin 1 → ℝ))) (1 : ℝ) hs_meas] at hIntegral
  simpa [fin1RealLaw_apply_Ioi, tailIndicator, s] using hIntegral

/-- In dimension `1`, stochastic order implies pointwise CDF order for
the pushed-forward real laws. -/
private lemma cdf_le_of_stochasticLE_finOne
    {μ1 μ2 : ProbabilityMeasure (Fin 1 → ℝ)}
    (hStochastic : StochasticLE μ1 μ2) (x : ℝ) :
    ProbabilityTheory.cdf (fin1RealLaw μ2 : Measure ℝ) x ≤
      ProbabilityTheory.cdf (fin1RealLaw μ1 : Measure ℝ) x := by
  have htail :=
    measure_Ioi_le_of_stochasticLE_finOne (μ1 := μ1) (μ2 := μ2) hStochastic x
  have htailReal :
      (fin1RealLaw μ1 (Set.Ioi x) : ℝ) ≤ (fin1RealLaw μ2 (Set.Ioi x) : ℝ) := by
    exact_mod_cast htail
  have hrealIoi1 :
      ((fin1RealLaw μ1 : Measure ℝ)).real (Set.Ioi x) =
        (fin1RealLaw μ1 (Set.Ioi x) : ℝ) := by
    simpa using (ProbabilityMeasure.measureReal_eq_coe_coeFn (fin1RealLaw μ1) (Set.Ioi x))
  have hrealIoi2 :
      ((fin1RealLaw μ2 : Measure ℝ)).real (Set.Ioi x) =
        (fin1RealLaw μ2 (Set.Ioi x) : ℝ) := by
    simpa using (ProbabilityMeasure.measureReal_eq_coe_coeFn (fin1RealLaw μ2) (Set.Ioi x))
  have hsplit1 :
      ProbabilityTheory.cdf (fin1RealLaw μ1 : Measure ℝ) x +
          (fin1RealLaw μ1 (Set.Ioi x) : ℝ) = 1 := by
    -- Proof comment: split the unit total mass of `fin1RealLaw μ1` into the closed lower tail
    -- and the complementary open upper tail.
    have hcompl : ((Set.Iic x : Set ℝ)ᶜ) = Set.Ioi x := by
      ext y
      simp
    have hsplit1' :
        ProbabilityTheory.cdf (fin1RealLaw μ1 : Measure ℝ) x +
            ((fin1RealLaw μ1 : Measure ℝ)).real (Set.Ioi x) = 1 := by
      rw [ProbabilityTheory.cdf_eq_real]
      calc
        ((fin1RealLaw μ1 : Measure ℝ)).real (Set.Iic x) +
            ((fin1RealLaw μ1 : Measure ℝ)).real (Set.Ioi x)
            = ((fin1RealLaw μ1 : Measure ℝ)).real Set.univ := by
                simpa [hcompl] using
                  (MeasureTheory.measureReal_add_measureReal_compl
                    (μ := (fin1RealLaw μ1 : Measure ℝ)) measurableSet_Iic)
        _ = 1 := by
              simpa using (ProbabilityMeasure.measureReal_eq_coe_coeFn (fin1RealLaw μ1) Set.univ)
    calc
      ProbabilityTheory.cdf (fin1RealLaw μ1 : Measure ℝ) x +
          (fin1RealLaw μ1 (Set.Ioi x) : ℝ)
          = ProbabilityTheory.cdf (fin1RealLaw μ1 : Measure ℝ) x +
              ((fin1RealLaw μ1 : Measure ℝ)).real (Set.Ioi x) := by
                rw [hrealIoi1]
      _ = 1 := hsplit1'
  have hsplit2 :
      ProbabilityTheory.cdf (fin1RealLaw μ2 : Measure ℝ) x +
          (fin1RealLaw μ2 (Set.Ioi x) : ℝ) = 1 := by
    -- Proof comment: the same complement identity holds for the second pushed-forward law.
    have hcompl : ((Set.Iic x : Set ℝ)ᶜ) = Set.Ioi x := by
      ext y
      simp
    have hsplit2' :
        ProbabilityTheory.cdf (fin1RealLaw μ2 : Measure ℝ) x +
            ((fin1RealLaw μ2 : Measure ℝ)).real (Set.Ioi x) = 1 := by
      rw [ProbabilityTheory.cdf_eq_real]
      calc
        ((fin1RealLaw μ2 : Measure ℝ)).real (Set.Iic x) +
            ((fin1RealLaw μ2 : Measure ℝ)).real (Set.Ioi x)
            = ((fin1RealLaw μ2 : Measure ℝ)).real Set.univ := by
                simpa [hcompl] using
                  (MeasureTheory.measureReal_add_measureReal_compl
                    (μ := (fin1RealLaw μ2 : Measure ℝ)) measurableSet_Iic)
        _ = 1 := by
              simpa using (ProbabilityMeasure.measureReal_eq_coe_coeFn (fin1RealLaw μ2) Set.univ)
    calc
      ProbabilityTheory.cdf (fin1RealLaw μ2 : Measure ℝ) x +
          (fin1RealLaw μ2 (Set.Ioi x) : ℝ)
          = ProbabilityTheory.cdf (fin1RealLaw μ2 : Measure ℝ) x +
              ((fin1RealLaw μ2 : Measure ℝ)).real (Set.Ioi x) := by
                rw [hrealIoi2]
      _ = 1 := hsplit2'
  linarith

/-- Inside the unclipped strip `(-(n + 1), n + 1)`, the scalar
quantizer is exactly the rescaled floor mesh. -/
private lemma scalarClipFloorQuantizer_eq_floor_div_of_abs_lt
    {n : ℕ} {x : ℝ} (hx : |x| < (n : ℝ) + 1) :
    scalarClipFloorQuantizer n x =
      ((⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℤ) : ℝ) / (n + 1 : ℕ) := by
  let m : ℕ := n + 1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hx_lower : -((m : ℝ)) < x := by simpa [m] using (abs_lt.mp hx).1
  have hx_upper : x < (m : ℝ) := by simpa [m] using (abs_lt.mp hx).2
  have hlower :
      -((m : ℤ) * m) ≤ ⌊(m : ℝ) * x⌋ := by
    rw [Int.le_floor]
    have hmul : (m : ℝ) * (-(m : ℝ)) < (m : ℝ) * x :=
      mul_lt_mul_of_pos_left hx_lower hm_pos
    have hmul' : -((m : ℝ) * m) ≤ (m : ℝ) * x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul.le
    exact_mod_cast hmul'
  have hupper :
      ⌊(m : ℝ) * x⌋ ≤ (m : ℤ) * m := by
    rw [Int.floor_le_iff]
    have hmul : (m : ℝ) * x < (m : ℝ) * (m : ℝ) :=
      mul_lt_mul_of_pos_left hx_upper hm_pos
    have hmul' : (m : ℝ) * x < (m : ℝ) * m + 1 := by
      have hsq : (m : ℝ) * (m : ℝ) < (m : ℝ) * m + 1 := by
        nlinarith
      exact hmul.trans hsq
    exact_mod_cast hmul'
  have hmin :
      min ((m : ℤ) * m) ⌊(m : ℝ) * x⌋ = ⌊(m : ℝ) * x⌋ := min_eq_right hupper
  have hmax :
      max (-((m : ℤ) * m)) ⌊(m : ℝ) * x⌋ = ⌊(m : ℝ) * x⌋ := max_eq_right hlower
  -- Proof comment: on the bounded box, the clip bounds are inactive, so only the floor mesh
  -- remains.
  change (((max (-((m : ℤ) * m)) (min ((m : ℤ) * m) ⌊(m : ℝ) * x⌋) : ℤ) : ℝ) / m) =
      (((⌊(m : ℝ) * x⌋ : ℤ) : ℝ) / m)
  rw [hmin, hmax]

/-- A coordinate gap larger than one mesh step forces the scalar
quantizer to become strictly ordered once clipping is inactive. -/
private lemma scalarClipFloorQuantizer_lt_of_meshGap
    {n : ℕ} {x y : ℝ}
    (hx : |x| < (n : ℝ) + 1)
    (hy : |y| < (n : ℝ) + 1)
    (hgap : y + ((n : ℝ) + 1)⁻¹ < x) :
    scalarClipFloorQuantizer n y < scalarClipFloorQuantizer n x := by
  have hm_pos : 0 < ((n : ℝ) + 1) := by positivity
  have hqx := scalarClipFloorQuantizer_eq_floor_div_of_abs_lt (n := n) hx
  have hqy := scalarClipFloorQuantizer_eq_floor_div_of_abs_lt (n := n) hy
  have hfloor :
      ⌊((n : ℝ) + 1) * y⌋ < ⌊((n : ℝ) + 1) * x⌋ := by
    rw [Int.lt_floor_iff]
    have hscaled : ((n : ℝ) + 1) * y + 1 < ((n : ℝ) + 1) * x := by
      have hmul := mul_lt_mul_of_pos_left hgap hm_pos
      have hinv : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := by
        field_simp [hm_pos.ne']
      simpa [mul_add, add_comm, add_left_comm, add_assoc, hinv] using hmul
    have hfloor_le : ((⌊((n : ℝ) + 1) * y⌋ : ℤ) : ℝ) ≤ ((n : ℝ) + 1) * y := Int.floor_le _
    linarith
  have hfloor_real :
      (((⌊((n : ℝ) + 1) * y⌋ : ℤ) : ℝ)) < (((⌊((n : ℝ) + 1) * x⌋ : ℤ) : ℝ)) := by
    exact_mod_cast hfloor
  -- Proof comment: after identifying both clipped floors with the plain floor mesh, strict
  -- inequality survives division by the positive scaling factor.
  calc
    scalarClipFloorQuantizer n y
        = (((⌊((n : ℝ) + 1) * y⌋ : ℤ) : ℝ)) / ((n : ℝ) + 1) := by simpa using hqy
    _ < (((⌊((n : ℝ) + 1) * x⌋ : ℤ) : ℝ)) / ((n : ℝ) + 1) :=
        div_lt_div_of_pos_right hfloor_real hm_pos
    _ = scalarClipFloorQuantizer n x := by simpa using hqx.symm

/-- A bounded strict coordinate gap is an open witness that a pair lies
outside the coordinatewise order relation. -/
private def strictGapBoxSet (d m R : ℕ) :
    Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {z | (∀ i, ‖z.1 i‖ < (R : ℝ) + 1 ∧ ‖z.2 i‖ < (R : ℝ) + 1) ∧
      ∃ i, z.2 i + ((m : ℝ) + 1)⁻¹ < z.1 i}

/-- The strict-gap box witnesses form open subsets of the strict
complement of the order relation. -/
private lemma isOpen_strictGapBoxSet (d m R : ℕ) :
    IsOpen (strictGapBoxSet d m R) := by
  let c : ℝ := (R : ℝ) + 1
  have hbox :
      IsOpen {x : Fin d → ℝ | ∀ i, ‖x i‖ < c} := by
    simpa [Set.pi, c] using
      (isOpen_set_pi Set.finite_univ
        (fun _ _ ↦
          (isOpen_lt continuous_norm continuous_const :
            IsOpen {x : ℝ | ‖x‖ < c})))
  have hgap :
      IsOpen {z : (Fin d → ℝ) × (Fin d → ℝ) |
          ∃ i, z.2 i + ((m : ℝ) + 1)⁻¹ < z.1 i} := by
    have hgap' :
        {z : (Fin d → ℝ) × (Fin d → ℝ) |
            ∃ i, z.2 i + ((m : ℝ) + 1)⁻¹ < z.1 i} =
          ⋃ i : Fin d, {z : (Fin d → ℝ) × (Fin d → ℝ) |
            z.2 i + ((m : ℝ) + 1)⁻¹ < z.1 i} := by
      ext z
      simp
    rw [hgap']
    refine isOpen_iUnion fun i ↦ ?_
    simpa using
      isOpen_lt
        (((continuous_apply i).comp continuous_snd).add continuous_const)
        ((continuous_apply i).comp continuous_fst)
  have hshape :
      strictGapBoxSet d m R =
        {z : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, ‖z.1 i‖ < c} ∩
          ({z : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, ‖z.2 i‖ < c} ∩
            {z : (Fin d → ℝ) × (Fin d → ℝ) | ∃ i, z.2 i + ((m : ℝ) + 1)⁻¹ < z.1 i}) := by
    ext z
    simp [strictGapBoxSet, c, and_assoc, forall_and]
  -- Proof comment: the bounded box and the strict gap condition are both open, so their
  -- intersection is open as well.
  rw [hshape]
  exact (hbox.preimage continuous_fst).inter ((hbox.preimage continuous_snd).inter hgap)

/-- Every strict-gap witness set lies inside the strict complement of
the coordinatewise order relation. -/
private lemma strictGapBoxSet_subset_not_ordered (d m R : ℕ) :
    strictGapBoxSet d m R ⊆
      ({z : (Fin d → ℝ) × (Fin d → ℝ) | ¬ z.1 ≤ z.2} :
        Set ((Fin d → ℝ) × (Fin d → ℝ))) := by
  intro z hz
  rcases hz.2 with ⟨i, hi⟩
  intro hle
  have hlt : z.2 i < z.1 i := by
    have hpos : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    linarith
  exact (not_lt_of_ge (hle i)) hlt

/-- On a bounded strict-gap witness set, sufficiently fine quantization
forces failure of the quantized order relation. -/
private lemma strictGapBoxSet_imp_quantizer_not_le
    {d m R n : ℕ} (hmn : m ≤ n) (hRn : R ≤ n) :
    strictGapBoxSet d m R ⊆
      ({z : (Fin d → ℝ) × (Fin d → ℝ) |
          ¬ coordGridQuantizer d n z.1 ≤ coordGridQuantizer d n z.2} :
        Set ((Fin d → ℝ) × (Fin d → ℝ))) := by
  intro z hz
  rcases hz with ⟨hbox, i, hi⟩
  have hmesh :
      ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := by
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hmn
    simpa [one_div] using (one_div_le_one_div_of_le (by positivity) hmn')
  have hgap : z.2 i + ((n : ℝ) + 1)⁻¹ < z.1 i := by
    have hadd : z.2 i + ((n : ℝ) + 1)⁻¹ ≤ z.2 i + ((m : ℝ) + 1)⁻¹ := by
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hmesh (z.2 i)
    exact lt_of_le_of_lt hadd hi
  have hbox1 : |z.1 i| < (n : ℝ) + 1 := by
    have hRn' : (R : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hRn
    exact lt_of_lt_of_le (hbox i).1 hRn'
  have hbox2 : |z.2 i| < (n : ℝ) + 1 := by
    have hRn' : (R : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hRn
    exact lt_of_lt_of_le (hbox i).2 hRn'
  have hlt :
      scalarClipFloorQuantizer n (z.2 i) <
        scalarClipFloorQuantizer n (z.1 i) :=
    scalarClipFloorQuantizer_lt_of_meshGap (x := z.1 i) (y := z.2 i)
      hbox1 hbox2 hgap
  intro hle
  exact (not_lt_of_ge (hle i)) hlt

/-- Every pair outside the coordinatewise order relation lies in some
bounded strict-gap witness set. -/
private lemma mem_iUnion_strictGapBoxSet_of_not_ordered {d : ℕ}
    {z : (Fin d → ℝ) × (Fin d → ℝ)} (hz : ¬ z.1 ≤ z.2) :
    z ∈ ⋃ m : ℕ, ⋃ R : ℕ, strictGapBoxSet d m R := by
  have hgapExists : ∃ i : Fin d, z.2 i < z.1 i := by
    simpa [Pi.le_def, not_forall] using hz
  rcases hgapExists with ⟨i, hi⟩
  have hdiff : 0 < z.1 i - z.2 i := sub_pos.mpr hi
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hdiff
  let R : ℕ :=
    (∑ j : Fin d, Nat.ceil ‖z.1 j‖) + ∑ j : Fin d, Nat.ceil ‖z.2 j‖
  have hR1 : ∀ j : Fin d, ‖z.1 j‖ < (R : ℝ) + 1 := by
    intro j
    have hj1 :
        Nat.ceil ‖z.1 j‖ ≤ ∑ k : Fin d, Nat.ceil ‖z.1 k‖ := by
      simpa using
        (Finset.single_le_sum
          (f := fun k : Fin d ↦ Nat.ceil ‖z.1 k‖)
          (s := Finset.univ)
          (fun k _ ↦ Nat.zero_le _)
          (Finset.mem_univ j))
    have hj2 : (Nat.ceil ‖z.1 j‖ : ℝ) ≤ R := by
      exact_mod_cast (le_trans hj1 (Nat.le_add_right _ _))
    have hzj : ‖z.1 j‖ ≤ (Nat.ceil ‖z.1 j‖ : ℝ) := Nat.le_ceil _
    linarith
  have hR2 : ∀ j : Fin d, ‖z.2 j‖ < (R : ℝ) + 1 := by
    intro j
    have hj1 :
        Nat.ceil ‖z.2 j‖ ≤ ∑ k : Fin d, Nat.ceil ‖z.2 k‖ := by
      simpa using
        (Finset.single_le_sum
          (f := fun k : Fin d ↦ Nat.ceil ‖z.2 k‖)
          (s := Finset.univ)
          (fun k _ ↦ Nat.zero_le _)
          (Finset.mem_univ j))
    have hj2 : (Nat.ceil ‖z.2 j‖ : ℝ) ≤ R := by
      exact_mod_cast (le_trans hj1 (Nat.le_add_left _ _))
    have hzj : ‖z.2 j‖ ≤ (Nat.ceil ‖z.2 j‖ : ℝ) := Nat.le_ceil _
    linarith
  have hgap : z.2 i + ((m : ℝ) + 1)⁻¹ < z.1 i := by
    have hm' : ((m : ℝ) + 1)⁻¹ < z.1 i - z.2 i := by simpa using hm
    linarith
  refine Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨R, ?_⟩⟩
  exact ⟨fun j ↦ ⟨hR1 j, hR2 j⟩, ⟨i, hgap⟩⟩

/-- Couplings with the prescribed marginals and mass one on each successive quantized order
event yield, by a weak limit, a coupling with mass one on the coordinatewise order relation. -/
private lemma existsOrderedCoupling_of_quantizedApproximants {d : ℕ}
    {μ1 μ2 : ProbabilityMeasure (Fin d → ℝ)}
    (hQuantized :
      ∀ n : ℕ,
        ∃ φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)),
          IsCoupling φ μ1 μ2 ∧
            (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
              {z | coordGridQuantizer d n z.1 ≤ coordGridQuantizer d n z.2} = 1) :
    ∃ φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)),
      IsCoupling φ μ1 μ2 ∧
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) {z | z.1 ≤ z.2} = 1 := by
  classical
  choose φSeq hφSeqCoupling hφSeqOrdered using hQuantized
  have hTightμ1 :
      MeasureTheory.IsTightMeasureSet
        {((μ1 : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))} := by
    simpa using
      (MeasureTheory.isTightMeasureSet_singleton
        (μ := (μ1 : Measure (Fin d → ℝ))))
  have hTightμ2 :
      MeasureTheory.IsTightMeasureSet
        {((μ2 : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ))} := by
    simpa using
      (MeasureTheory.isTightMeasureSet_singleton
        (μ := (μ2 : Measure (Fin d → ℝ))))
  have hTightRange :
      MeasureTheory.IsTightMeasureSet
        {((φSeq n : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ))) :
            Measure ((Fin d → ℝ) × (Fin d → ℝ))) | n} := by
    rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTightμ1
    rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTightμ2
    rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K1, hK1Compact, hK1Tail⟩ := hTightμ1 (ε / 2) (ENNReal.half_pos (ne_of_gt hε))
    obtain ⟨K2, hK2Compact, hK2Tail⟩ := hTightμ2 (ε / 2) (ENNReal.half_pos (ne_of_gt hε))
    let K : Set (Fin d → ℝ) := K1 ∪ K2
    refine ⟨K ×ˢ K, hK1Compact.union hK2Compact |>.prod (hK1Compact.union hK2Compact), ?_⟩
    intro ρ hρ
    rcases hρ with ⟨n, rfl⟩
    have hKMeas : MeasurableSet K := (hK1Compact.union hK2Compact).isClosed.measurableSet
    have hTail1 : (μ1 : Measure (Fin d → ℝ)) Kᶜ ≤ ε / 2 := by
      -- Proof comment: enlarging the compact set can only decrease the marginal tail mass.
      have hSubset : Kᶜ ⊆ K1ᶜ := by
        intro x hx hxK1
        exact hx (Or.inl hxK1)
      exact (measure_mono hSubset).trans (hK1Tail _ (by simp))
    have hTail2 : (μ2 : Measure (Fin d → ℝ)) Kᶜ ≤ ε / 2 := by
      -- Proof comment: the second marginal tail is handled in the same way using `K2`.
      have hSubset : Kᶜ ⊆ K2ᶜ := by
        intro x hx hxK2
        exact hx (Or.inr hxK2)
      exact (measure_mono hSubset).trans (hK2Tail _ (by simp))
    -- Proof comment: a common compact box controls every coupling because both marginals are
    -- fixed along the whole sequence.
    calc
      ((φSeq n : Measure ((Fin d → ℝ) × (Fin d → ℝ))) ((K ×ˢ K)ᶜ))
          ≤ (μ1 : Measure (Fin d → ℝ)) Kᶜ + (μ2 : Measure (Fin d → ℝ)) Kᶜ :=
        measure_prodCompl_le_of_isCoupling (hφSeqCoupling n) hKMeas
      _ ≤ ε / 2 + ε / 2 := add_le_add hTail1 hTail2
      _ = ε := ENNReal.add_halves ε
  have hCompactRange :
      IsCompact (closure (Set.range φSeq)) := by
    simpa using
      (isCompact_closure_of_isTightMeasureSet
        (S := Set.range φSeq)
        (by simpa using hTightRange))
  have hRangeClosure :
      ∀ n : ℕ, φSeq n ∈ closure (Set.range φSeq) := by
    intro n
    exact subset_closure ⟨n, rfl⟩
  rcases hCompactRange.tendsto_subseq hRangeClosure with ⟨φ, _, σ, hσmono, hσTendsto⟩
  have hClosedCoupling :
      IsClosed
        {π : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)) | IsCoupling π μ1 μ2} := by
    let fstPush :
        ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)) →
          ProbabilityMeasure (Fin d → ℝ) :=
      fun π ↦ π.map continuous_fst.measurable.aemeasurable
    let sndPush :
        ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)) →
          ProbabilityMeasure (Fin d → ℝ) :=
      fun π ↦ π.map continuous_snd.measurable.aemeasurable
    have hfstCont : Continuous fstPush := ProbabilityMeasure.continuous_map continuous_fst
    have hsndCont : Continuous sndPush := ProbabilityMeasure.continuous_map continuous_snd
    have hDescr :
        {π : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)) | IsCoupling π μ1 μ2} =
          fstPush ⁻¹' {μ1} ∩ sndPush ⁻¹' {μ2} := by
      ext π
      simp [fstPush, sndPush, isCoupling_iff]
    -- Proof comment: exact marginal constraints are closed because both coordinate pushforwards
    -- vary continuously in the weak topology.
    rw [hDescr]
    exact (isClosed_singleton.preimage hfstCont).inter
      (isClosed_singleton.preimage hsndCont)
  have hCouplingLimit : IsCoupling φ μ1 μ2 := by
    -- Proof comment: every measure in the subsequence is a coupling of the same marginals, so the
    -- weak limit stays inside the closed coupling set.
    exact hClosedCoupling.mem_of_tendsto hσTendsto
      (Filter.Eventually.of_forall fun n ↦ hφSeqCoupling (σ n))
  have hGapZero :
      ∀ m R : ℕ,
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (strictGapBoxSet d m R) = 0 := by
    intro m R
    have hEventuallyZero :
        ∀ᶠ k in Filter.atTop,
          ((φSeq (σ k) : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (strictGapBoxSet d m R)) = 0 := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨max m R, ?_⟩
      intro k hk
      have hkσ : k ≤ σ k := StrictMono.id_le hσmono k
      have hmσ : m ≤ σ k := by
        exact le_trans (le_max_left _ _) (le_trans hk hkσ)
      have hRσ : R ≤ σ k := by
        exact le_trans (le_max_right _ _) (le_trans hk hkσ)
      have hSubset :
          strictGapBoxSet d m R ⊆
            ({z : (Fin d → ℝ) × (Fin d → ℝ) |
                ¬ coordGridQuantizer d (σ k) z.1 ≤ coordGridQuantizer d (σ k) z.2} :
              Set ((Fin d → ℝ) × (Fin d → ℝ))) :=
        strictGapBoxSet_imp_quantizer_not_le (d := d) (m := m) (R := R) hmσ hRσ
      have hQuantizedMeas :
          MeasurableSet
            ({z : (Fin d → ℝ) × (Fin d → ℝ) |
                coordGridQuantizer d (σ k) z.1 ≤ coordGridQuantizer d (σ k) z.2} :
              Set ((Fin d → ℝ) × (Fin d → ℝ))) := by
        let quantizedPair :
            ((Fin d → ℝ) × (Fin d → ℝ)) → ((Fin d → ℝ) × (Fin d → ℝ)) :=
          fun z ↦ (coordGridQuantizer d (σ k) z.1, coordGridQuantizer d (σ k) z.2)
        have hQuantizedPairMeas : Measurable quantizedPair := by
          exact ((measurable_coordGridQuantizer d (σ k)).comp measurable_fst).prodMk
            ((measurable_coordGridQuantizer d (σ k)).comp measurable_snd)
        -- Proof comment: the quantized order event is the preimage of the ambient ordered set
        -- under the measurable quantizer pair map.
        change MeasurableSet (quantizedPair ⁻¹'
          ({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
            Set ((Fin d → ℝ) × (Fin d → ℝ))))
        exact (measurableSet_le' (α := Fin d → ℝ)).preimage hQuantizedPairMeas
      have hNotQuantizedZero :
          ((φSeq (σ k) : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
              ({z : (Fin d → ℝ) × (Fin d → ℝ) |
                  ¬ coordGridQuantizer d (σ k) z.1 ≤ coordGridQuantizer d (σ k) z.2} :
                Set ((Fin d → ℝ) × (Fin d → ℝ)))) = 0 := by
        exact
          (MeasureTheory.prob_compl_eq_zero_iff hQuantizedMeas).2 (hφSeqOrdered (σ k))
      exact le_antisymm ((measure_mono hSubset).trans hNotQuantizedZero.le) bot_le
    have hGapLiminf :
        Filter.liminf
            (fun k ↦
              ((φSeq (σ k) : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (strictGapBoxSet d m R)))
            Filter.atTop = 0 := by
      have hEventuallyEqZero :
          (fun k ↦
            ((φSeq (σ k) : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (strictGapBoxSet d m R))) =ᶠ[Filter.atTop]
            fun _ ↦ (0 : ℝ≥0∞) := hEventuallyZero
      refine Filter.Tendsto.liminf_eq ?_
      exact tendsto_const_nhds.congr' hEventuallyEqZero.symm
    -- Proof comment: each strict-gap witness set is eventually excluded by sufficiently fine
    -- quantizers, so Portmanteau forces zero mass on that open witness in the limit.
    refine le_antisymm ?_ bot_le
    calc
      (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (strictGapBoxSet d m R)
          ≤ Filter.liminf
              (fun k ↦
                ((φSeq (σ k) : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (strictGapBoxSet d m R)))
              Filter.atTop :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto
          (μ := φ) (μs := fun k ↦ φSeq (σ k)) hσTendsto
          (G := strictGapBoxSet d m R) (isOpen_strictGapBoxSet d m R)
      _ = 0 := hGapLiminf
  have hStrictComplement :
      ({z : (Fin d → ℝ) × (Fin d → ℝ) | ¬ z.1 ≤ z.2} :
          Set ((Fin d → ℝ) × (Fin d → ℝ))) =
        ⋃ m : ℕ, ⋃ R : ℕ, strictGapBoxSet d m R := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion_strictGapBoxSet_of_not_ordered hz
    · intro hz
      rcases Set.mem_iUnion.1 hz with ⟨m, hz⟩
      rcases Set.mem_iUnion.1 hz with ⟨R, hz⟩
      exact strictGapBoxSet_subset_not_ordered d m R hz
  have hStrictComplementZero :
      (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
        ({z : (Fin d → ℝ) × (Fin d → ℝ) | ¬ z.1 ≤ z.2} :
          Set ((Fin d → ℝ) × (Fin d → ℝ))) = 0 := by
    rw [hStrictComplement]
    refine le_antisymm ?_ bot_le
    calc
      (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (⋃ m : ℕ, ⋃ R : ℕ, strictGapBoxSet d m R)
          ≤ ∑' m : ℕ,
              (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (⋃ R : ℕ, strictGapBoxSet d m R) :=
        MeasureTheory.measure_iUnion_le (fun m ↦ ⋃ R : ℕ, strictGapBoxSet d m R)
      _ ≤ ∑' m : ℕ, ∑' R : ℕ,
            (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (strictGapBoxSet d m R) := by
          gcongr with m
          exact MeasureTheory.measure_iUnion_le (fun R ↦ strictGapBoxSet d m R)
      _ = 0 := by simp [hGapZero]
  have hOrderedComplement :
      (({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
          Set ((Fin d → ℝ) × (Fin d → ℝ)))ᶜ) =
        ({z : (Fin d → ℝ) × (Fin d → ℝ) | ¬ z.1 ≤ z.2} :
          Set ((Fin d → ℝ) × (Fin d → ℝ))) := by
    ext z
    simp
  have hOrderedMass :
      (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) {z | z.1 ≤ z.2} = 1 := by
    have hOrderedComplZero :
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
          (({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
              Set ((Fin d → ℝ) × (Fin d → ℝ)))ᶜ) = 0 := by
      simpa [hOrderedComplement] using hStrictComplementZero
    have hComplEq :
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
            (({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
                Set ((Fin d → ℝ) × (Fin d → ℝ)))ᶜ) =
          1 -
            (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
              ({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
                Set ((Fin d → ℝ) × (Fin d → ℝ))) :=
      MeasureTheory.prob_compl_eq_one_sub (μ := (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))))
        (measurableSet_le' (α := Fin d → ℝ))
    rw [hOrderedComplZero] at hComplEq
    have hOneLe :
        1 ≤
          (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
            ({z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 ≤ z.2} :
              Set ((Fin d → ℝ) × (Fin d → ℝ))) := by
      exact (tsub_eq_zero_iff_le.mp hComplEq.symm)
    exact le_antisymm MeasureTheory.prob_le_one hOneLe
  exact ⟨φ, hCouplingLimit, hOrderedMass⟩

/-- In positive dimension, stochastic domination yields a coupling of
the given marginals with mass one on the coordinatewise order relation. -/
private lemma existsOrderedCoupling_of_stochasticLE_pos {d : ℕ}
    (hd : d ≠ 0) {μ1 μ2 : ProbabilityMeasure (Fin d → ℝ)}
    (hStochastic : StochasticLE μ1 μ2) :
    ∃ φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)),
      IsCoupling φ μ1 μ2 ∧
        (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) {z | z.1 ≤ z.2} = 1 := by
  by_cases h1 : d = 1
  · subst h1
    have hcdf :
        ∀ x : ℝ,
          ProbabilityTheory.cdf (fin1RealLaw μ2 : Measure ℝ) x ≤
            ProbabilityTheory.cdf (fin1RealLaw μ1 : Measure ℝ) x := by
      -- Proof comment: in dimension `1`, `StochasticLE` already gives the required CDF order
      -- after reading singleton vectors by their unique coordinate.
      intro x
      exact cdf_le_of_stochasticLE_finOne (μ1 := μ1) (μ2 := μ2) hStochastic x
    rcases existsOrderedRealCoupling_of_cdf_le hcdf with ⟨ψ, hψCoupling, hψOrdered⟩
    refine ⟨ψ.map measurable_realPairToFin1Pair.aemeasurable, ?_, ?_⟩
    · -- Proof comment: the real ordered coupling transports back to the original `Fin 1 → ℝ`
      -- marginals coordinatewise.
      exact isCoupling_map_realPairToFin1Pair hψCoupling
    · -- Proof comment: the ordered support event is invariant under the same back-transport.
      exact orderedMassOne_map_realPairToFin1Pair hψOrdered
  · -- Use finite quantizations and pass to a weak limit.
    have hQuantizedUpper :
        ∀ n : ℕ,
          let s := quantizedRange d n
          let ν1 : ProbabilityMeasure s := μ1.map (measurable_quantizedRangeMap d n).aemeasurable
          let ν2 : ProbabilityMeasure s := μ2.map (measurable_quantizedRangeMap d n).aemeasurable
          ∀ U : Set s, IsUpperSet U → (ν1 : Measure s) U ≤ (ν2 : Measure s) U := by
      intro n
      -- Stochastic order of the quantized laws compares upper-set masses on the finite image.
      exact upperSetLE_of_stochasticLE_quantizedRange
        (d := d) (n := n) (μ1 := μ1) (μ2 := μ2)
        (stochasticLE_map_coordGridQuantizer (d := d) (n := n) hStochastic)
    have hQuantizedCoupling :
        ∀ n : ℕ,
          ∃ ψ : ProbabilityMeasure ((quantizedRange d n) × (quantizedRange d n)),
            IsCoupling ψ
              (μ1.map (measurable_quantizedRangeMap d n).aemeasurable)
              (μ2.map (measurable_quantizedRangeMap d n).aemeasurable) ∧
              (ψ : Measure ((quantizedRange d n) × (quantizedRange d n)))
                {z | z.1 ≤ z.2} = 1 := by
      intro n
      -- Local instance justification (proof-local temporary data): these finite sums enumerate the actual quantizer range.
      letI : Fintype (quantizedRange d n) := (coordGridQuantizer_range_finite d n).fintype
      exact existsOrderedCoupling_finite_of_hall
        (ν1 := μ1.map (measurable_quantizedRangeMap d n).aemeasurable)
        (ν2 := μ2.map (measurable_quantizedRangeMap d n).aemeasurable)
        (hallCondition_of_upperSetLE_finite (hUpper := hQuantizedUpper n))
    have hAmbientQuantized :
        ∀ n : ℕ,
          ∃ φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)),
            IsCoupling φ μ1 μ2 ∧
              (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ)))
                {z | coordGridQuantizer d n z.1 ≤ coordGridQuantizer d n z.2} = 1 := by
      intro n
      rcases hQuantizedCoupling n with ⟨ψ, hψCoupling, hψOrdered⟩
      -- Proof comment: lift each finite ordered coupling to the original marginals.
      exact existsExactCoupling_of_quantizedCoupling
        (μ1 := μ1) (μ2 := μ2) hψCoupling hψOrdered
    -- Proof comment: pass from the quantized order events to the coordinatewise order event by weak convergence.
    exact existsOrderedCoupling_of_quantizedApproximants hAmbientQuantized

/-- Strassen’s theorem for coordinatewise order on finite-dimensional real vectors.
Stochastic domination is equivalent to a coupling with the two prescribed marginals and
mass one on ordered pairs. -/
theorem stochasticLE_iff_exists_ordered_coupling {d : ℕ}
    {μ1 μ2 : ProbabilityMeasure (Fin d → ℝ)} :
    StochasticLE μ1 μ2 ↔
      ∃ φ : ProbabilityMeasure ((Fin d → ℝ) × (Fin d → ℝ)),
        IsCoupling φ μ1 μ2 ∧
          (φ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) {z | z.1 ≤ z.2} = 1 := by
  constructor
  · intro hStochastic
    by_cases h0 : d = 0
    · subst h0
      -- Proof comment: in dimension `0`, the product coupling is already ordered.
      exact existsOrderedCoupling_finZero μ1 μ2
    · exact existsOrderedCoupling_of_stochasticLE_pos h0 hStochastic
  · rintro ⟨φ, hCoupling, hOrderedMass⟩
    -- Proof comment: the reverse implication is the packaged coupling-to-order argument.
    exact stochasticLE_of_isCoupling_of_orderedMassOne hCoupling hOrderedMass

end ProbabilityTheory
