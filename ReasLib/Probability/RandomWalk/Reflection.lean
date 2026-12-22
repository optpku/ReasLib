/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartialSum.Hitting
public import ReasLib.Probability.Independence.IID
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection principle for random walks with symmetric increments

For independent, identically distributed symmetric real increments, the probability
that a partial sum reaches or exceeds a positive level `a` by time `n` is at most
`2 P(Sₙ ≥ a) - P(Sₙ = a)`. Reflecting the increments after the first crossing
preserves their law. If the increments lie in `{-1, 0, 1}` almost surely and `a` is a
positive integer, the first crossing lands exactly at `a` and the bound is an equality.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

universe u

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

section

variable (Y : ℕ → Ω → ℝ)

omit [IsProbabilityMeasure μ] in
/-- Every increment of an i.i.d. family is a.e.-measurable because each
coordinate has the same law as `Y 0`. -/
private lemma incrementAEMeasurable (hY_iid : IsIID Y μ) (i : ℕ) :
    AEMeasurable (Y i) μ := by
  -- Proof comment: identical distribution with the `0`th increment provides the needed
  -- a.e.-measurability of the `i`th coordinate.
  simpa using (hY_iid.identDistrib i 0).aemeasurable_fst

omit [IsProbabilityMeasure μ] in
/-- Every finite partial sum is a.e.-measurable. -/
private lemma partialSumAEMeasurable (hY_iid : IsIID Y μ) (n : ℕ) :
    AEMeasurable (partialSum Y n) μ := by
  -- Proof comment: finite sums preserve a.e.-measurability, so it suffices to sum the
  -- a.e.-measurable increments over `Finset.range n`.
  exact Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦
    incrementAEMeasurable Y hY_iid i

omit [IsProbabilityMeasure μ] in
/-- The shifted tail block sum has the same law as its negative. -/
private lemma tailBlockSum_identDistrib_neg (hY_iid : IsIID Y μ)
    (hY_symm : IdentDistrib (Y 0) (fun ω ↦ -Y 0 ω) μ μ) {n k : ℕ} (hk : k ≤ n) :
    IdentDistrib
      (fun ω ↦ (∑ i : Fin (n - k), Y (k + i) ω))
      (fun ω ↦ -(∑ i : Fin (n - k), Y (k + i) ω))
      μ μ := by
  let shifted : Fin (n - k) → Ω → ℝ := fun i ω ↦ Y (k + i) ω
  have hShiftCoord :
      ∀ i : Fin (n - k), IdentDistrib (shifted i) (fun ω ↦ -shifted i ω) μ μ := by
    intro i
    -- Proof comment: each shifted increment has the law of `Y 0`, hence also the law of its
    -- negative by symmetry of the common increment distribution.
    exact ((hY_iid.identDistrib (k + i) 0).trans hY_symm).trans
      ((hY_iid.identDistrib (k + i) 0).symm.comp measurable_neg)
  have hShiftInd : iIndepFun shifted μ := by
    -- Proof comment: reindex the i.i.d. family along the injective shift `i ↦ k + i`.
    have hInjective : Function.Injective (fun i : Fin (n - k) ↦ k + i) := by
      intro i j hij
      apply Fin.ext
      exact Nat.add_left_cancel hij
    simpa [shifted] using hY_iid.iIndepFun.precomp hInjective
  have hShiftNegInd : iIndepFun (fun i : Fin (n - k) ↦ fun ω ↦ -shifted i ω) μ := by
    -- Proof comment: independence is preserved under measurable coordinatewise negation.
    exact hShiftInd.comp (fun _ ↦ fun x : ℝ ↦ -x) (fun _ ↦ measurable_neg)
  have hVec :
      IdentDistrib
        (fun ω ↦ fun i : Fin (n - k) ↦ shifted i ω)
        (fun ω ↦ fun i : Fin (n - k) ↦ -shifted i ω)
        μ μ :=
    IdentDistrib.pi hShiftCoord hShiftInd hShiftNegInd
  have hSum :
      IdentDistrib
        (fun ω ↦ (∑ i : Fin (n - k), shifted i ω))
        (fun ω ↦ (∑ i : Fin (n - k), -shifted i ω))
        μ μ := by
    -- Proof comment: summing the future block is a measurable postcomposition of the tuple law.
    exact hVec.comp (MeasureTheory.measurable_fin_sum_apply (n - k))
  have hNegTail :
      (fun ω ↦ (∑ i : Fin (n - k), -shifted i ω)) =ᵐ[μ]
        (fun ω ↦ -(∑ i : Fin (n - k), shifted i ω)) :=
    Filter.Eventually.of_forall fun ω ↦ by
      simp
  -- Rewrite the sum of the negated increments as the negation of the tail sum.
  exact hSum.trans <| IdentDistrib.of_ae_eq hSum.aemeasurable_snd hNegTail

/-- The canonical prefix/tail observable for a fixed layer `k ≤ n`. -/
private def prefixTailPair (n k : ℕ) (ω : Ω) : (Fin k → ℝ) × ℝ :=
  ((fun i : Fin k ↦ Y i ω),
    (∑ i : Fin (n - k), Y (k + i) ω))

/-- Reflect the tail-sum coordinate while keeping the prefix fixed. -/
private def reflectedPrefixTailPair (n k : ℕ) (ω : Ω) : (Fin k → ℝ) × ℝ :=
  ((fun i : Fin k ↦ Y i ω),
    -(∑ i : Fin (n - k), Y (k + i) ω))

/-- The pair-space event encoding a first-hit prefix together with a
terminal endpoint still lying below `a`. -/
private def firstHitTerminalBelowSet (k : ℕ) (a : ℝ) : Set ((Fin k → ℝ) × ℝ) :=
  {p | p.1 ∈ firstHitPrefixSet k a ∧ prefixVec k p.1 k + p.2 < a}

/-- The pair-space below-terminal event is measurable. -/
private lemma measurableSet_firstHitTerminalBelowSet (k : ℕ) (a : ℝ) :
    MeasurableSet (firstHitTerminalBelowSet k a) := by
  -- Proof comment: this is the intersection of the measurable first-hit prefix condition with a
  -- measurable affine threshold in the tail coordinate.
  have hPrefix :
      MeasurableSet {p : (Fin k → ℝ) × ℝ | p.1 ∈ firstHitPrefixSet k a} :=
    (measurableSet_firstHitPrefixSet k a).preimage measurable_fst
  have hEndpoint :
      MeasurableSet {p : (Fin k → ℝ) × ℝ | prefixVec k p.1 k + p.2 < a} := by
    exact
      measurableSet_lt
        (((measurable_prefixVec k k).comp measurable_fst).add measurable_snd)
        measurable_const
  change
    MeasurableSet
      ({p : (Fin k → ℝ) × ℝ | p.1 ∈ firstHitPrefixSet k a} ∩
        {p : (Fin k → ℝ) × ℝ | prefixVec k p.1 k + p.2 < a})
  exact hPrefix.inter hEndpoint

/-- The reflected prefix/tail pair has the same law as the original
pair. -/
private lemma prefixTailSumPair_identDistrib_reflect
    (hY_iid : IsIID Y μ)
    (hY_symm : IdentDistrib (Y 0) (fun ω ↦ -Y 0 ω) μ μ)
    {n k : ℕ} (hk : k ≤ n) :
    IdentDistrib (prefixTailPair (Y := Y) n k) (reflectedPrefixTailPair (Y := Y) n k) μ μ := by
  let prefixTuple : Ω → Fin k → ℝ := fun ω i ↦ Y i ω
  let tailSum : Ω → ℝ := fun ω ↦
    (∑ i : Fin (n - k), Y (k + i) ω)
  have hPrefixAe : AEMeasurable prefixTuple μ := by
    -- Proof comment: the prefix tuple is coordinatewise a.e.-measurable.
    refine AEMeasurable.of_eval fun i ↦ ?_
    simpa [prefixTuple] using incrementAEMeasurable (Y := Y) hY_iid (i : ℕ)
  have hIndepTail : IndepFun prefixTuple tailSum μ := by
    -- Proof comment: compose prefix/future-tuple independence with the measurable sum on the
    -- future coordinates.
    have hFiniteIndep : iIndepFun (fun i : Fin n ↦ Y i) μ :=
      hY_iid.iIndepFun.precomp Fin.val_injective
    have hRaw := iIndepFun.indepFun_prefix_future Y hk hFiniteIndep
      (fun i ↦ incrementAEMeasurable Y hY_iid i)
    exact hRaw.comp measurable_id (MeasureTheory.measurable_fin_sum_apply (n - k))
  have hIndepNegTail : IndepFun prefixTuple (fun ω ↦ -tailSum ω) μ := by
    -- Proof comment: tail negation preserves independence because negation is measurable.
    exact hIndepTail.neg_right
  -- Proof comment: combine the fixed prefix law with the reflected tail law on the product space.
  exact IdentDistrib.prodMk (IdentDistrib.refl hPrefixAe)
    (tailBlockSum_identDistrib_neg Y hY_iid hY_symm hk) hIndepTail hIndepNegTail

omit [MeasurableSpace Ω] in
/-- The below-terminal pair event pulls back to the concrete first-hit
layer intersected with `{partialSum Y n < a}`. -/
private lemma prefixTailPair_mem_firstHitTerminalBelowSet_iff
    {n k : ℕ} (hk : k ≤ n) (a : ℝ) (ω : Ω) :
    ω ∈ prefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k a ↔
      ω ∈ firstHitEvent Y a k ∧ partialSum Y n ω < a := by
  have hPrefixEq :
      prefixVec k (fun i : Fin k ↦ Y i ω) k = partialSum Y k ω :=
    prefixVec_eq_partialSum Y (show k ≤ k by rfl) ω
  have hTailEq :
      (∑ i : Fin (n - k), Y (k + i) ω) =
        partialSum Y n ω - partialSum Y k ω :=
    futureVecSum_eq_tail_increment Y hk ω
  constructor
  · intro hω
    rcases hω with ⟨hPrefix, hBelow⟩
    refine ⟨(prefixTuple_mem_firstHitPrefixSet_iff Y a ω).mp hPrefix, ?_⟩
    have hTerminal :
        partialSum Y k ω + (partialSum Y n ω - partialSum Y k ω) < a := by
      simpa [prefixTailPair, firstHitTerminalBelowSet, hPrefixEq, hTailEq] using hBelow
    linarith
  · rintro ⟨hLayer, hBelow⟩
    refine ⟨(prefixTuple_mem_firstHitPrefixSet_iff Y a ω).mpr hLayer, ?_⟩
    have hTerminal :
        partialSum Y k ω + (partialSum Y n ω - partialSum Y k ω) < a := by
      linarith
    simpa [prefixTailPair, firstHitTerminalBelowSet, hPrefixEq, hTailEq] using hTerminal

omit [MeasurableSpace Ω] in
/-- The reflected below-terminal pair event has a stable pointwise
normal form on `Ω`. -/
private lemma reflectedPrefixTailPair_mem_firstHitTerminalBelowSet_iff
    {n k : ℕ} (hk : k ≤ n) (a : ℝ) (ω : Ω) :
    ω ∈ reflectedPrefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k a ↔
      ω ∈ firstHitEvent Y a k ∧
        (partialSum Y k ω - (partialSum Y n ω - partialSum Y k ω) < a) := by
  have hPrefixEq :
      prefixVec k (fun i : Fin k ↦ Y i ω) k = partialSum Y k ω :=
    prefixVec_eq_partialSum Y (show k ≤ k by rfl) ω
  have hTailEq :
      (∑ i : Fin (n - k), Y (k + i) ω) =
        partialSum Y n ω - partialSum Y k ω :=
    futureVecSum_eq_tail_increment Y hk ω
  constructor
  · intro hω
    rcases hω with ⟨hPrefix, hBelow⟩
    refine ⟨(prefixTuple_mem_firstHitPrefixSet_iff Y a ω).mp hPrefix, ?_⟩
    have hTerminal :
        partialSum Y k ω + (partialSum Y k ω - partialSum Y n ω) < a := by
      simpa [reflectedPrefixTailPair, firstHitTerminalBelowSet, hPrefixEq, hTailEq] using hBelow
    linarith
  · rintro ⟨hLayer, hBelow⟩
    refine ⟨(prefixTuple_mem_firstHitPrefixSet_iff Y a ω).mpr hLayer, ?_⟩
    have hTerminal :
        partialSum Y k ω + (partialSum Y k ω - partialSum Y n ω) < a := by
      linarith
    simpa [reflectedPrefixTailPair, firstHitTerminalBelowSet, hPrefixEq, hTailEq] using hTerminal

omit [MeasurableSpace Ω] in
/-- Intersecting a first-hit layer with the terminal `<`, `=`, and `≥`
events has stable set-theoretic normal forms. -/
private lemma firstHitLayer_terminalPartition
    {n k : ℕ} (a : ℝ) :
    (firstHitEvent Y a k \ {ω | partialSum Y n ω < a} =
        firstHitEvent Y a k ∩ {ω | a ≤ partialSum Y n ω}) ∧
      ((firstHitEvent Y a k ∩ {ω | a ≤ partialSum Y n ω}) \
          {ω | partialSum Y n ω = a} =
        firstHitEvent Y a k ∩ {ω | a < partialSum Y n ω}) := by
  constructor
  · -- Proof comment: removing the strict-below terminal event is the same as intersecting with
    -- its order-theoretic complement `{a ≤ partialSum Y n}`.
    ext ω
    simp [not_lt]
  · -- Proof comment: inside `{a ≤ partialSum Y n}`, removing the equality slice leaves the strict
    -- above event.
    ext ω
    simp [lt_iff_le_and_ne, ne_comm, and_left_comm, and_assoc]

omit [MeasurableSpace Ω] in
/-- The below-terminal pair event pulls back to the concrete first-hit
layer intersected with `{partialSum Y n < a}`. -/
private lemma prefixTailPair_preimage_firstHitTerminalBelowSet
    {n k : ℕ} (hk : k ≤ n) (a : ℝ) :
    prefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k a =
      firstHitEvent Y a k ∩ {ω | partialSum Y n ω < a} := by
  -- Apply the pointwise equivalence by set extensionality.
  ext ω
  rw [prefixTailPair_mem_firstHitTerminalBelowSet_iff (Y := Y) hk a ω]
  simp [Set.mem_inter_iff]

omit [MeasurableSpace Ω] in
/-- Reflecting the tail sends the below-terminal pair event into the
strict-above terminal event on the same first-hit layer. -/
private lemma reflectedPrefixTailPair_preimage_firstHitTerminalBelowSet_subset_above
    {n k : ℕ} (hk : k ≤ n) (a : ℝ) :
    reflectedPrefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k a ⊆
      firstHitEvent Y a k ∩ {ω | a < partialSum Y n ω} := by
  -- Proof comment: after the pointwise normalization, the reflected endpoint inequality is a
  -- one-line `linarith` consequence of `a ≤ partialSum Y k`.
  intro ω hω
  rw [reflectedPrefixTailPair_mem_firstHitTerminalBelowSet_iff (Y := Y) hk a ω] at hω
  rcases hω with ⟨hLayer, hBelow⟩
  rcases hLayer with ⟨hPrev, hge⟩
  have hAbove : a < partialSum Y n ω := by
    linarith
  exact ⟨⟨hPrev, hge⟩, hAbove⟩

omit [MeasurableSpace Ω] in
/-- If the first-hit layer lands exactly at `a`, then every strict-above
terminal endpoint arises from the reflected below-terminal pair event. -/
private lemma above_mem_reflected_preimage_of_exact_hit
    {n k : ℕ} (hk : k ≤ n) {a : ℕ} {ω : Ω}
    (hLayer : ω ∈ firstHitEvent Y (a : ℝ) k)
    (hExact : partialSum Y k ω = (a : ℝ))
    (hAbove : (a : ℝ) < partialSum Y n ω) :
    ω ∈ reflectedPrefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k (a : ℝ) := by
  have hPrefix :
      (fun i : Fin k ↦ Y i ω) ∈ firstHitPrefixSet k (a : ℝ) :=
    (prefixTuple_mem_firstHitPrefixSet_iff Y (a : ℝ) ω).mpr hLayer
  have hPrefixEq :
      prefixVec k (fun i : Fin k ↦ Y i ω) k = partialSum Y k ω :=
    prefixVec_eq_partialSum Y (show k ≤ k by rfl) ω
  have hTailEq :
      (∑ i : Fin (n - k), Y (k + i) ω) =
        partialSum Y n ω - partialSum Y k ω :=
    futureVecSum_eq_tail_increment Y hk ω
  have hCancel : partialSum Y n ω = partialSum Y k ω + (partialSum Y n ω - partialSum Y k ω) := by
    ring
  have hReflected :
      partialSum Y k ω - (partialSum Y n ω - partialSum Y k ω) < (a : ℝ) := by
    linarith [hExact, hAbove, hCancel]
  refine ⟨hPrefix, ?_⟩
  simpa [reflectedPrefixTailPair, hPrefixEq, hTailEq, sub_eq_add_neg] using hReflected

/-- Reflecting the tail after a fixed first-hit layer sends the
below-threshold terminal event into the strict-above-threshold terminal event. -/
private lemma firstHitLayer_reflectionBelow_le_above
    (hY_iid : IsIID Y μ)
    (hY_symm : IdentDistrib (Y 0) (fun ω ↦ -Y 0 ω) μ μ)
    {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) (a : ℝ) :
    μ.real (firstHitEvent Y a k ∩ {ω | partialSum Y n ω < a}) ≤
      μ.real (firstHitEvent Y a k ∩ {ω | a < partialSum Y n ω}) := by
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hPairLaw :
      IdentDistrib (prefixTailPair (Y := Y) n k) (reflectedPrefixTailPair (Y := Y) n k) μ μ :=
    prefixTailSumPair_identDistrib_reflect (Y := Y) hY_iid hY_symm hk_le
  -- Compare both layer events through the same measurable set in the space of pairs.
  calc
    μ.real (firstHitEvent Y a k ∩ {ω | partialSum Y n ω < a}) =
        μ.real (prefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k a) := by
          rw [prefixTailPair_preimage_firstHitTerminalBelowSet (Y := Y) hk_le a]
    _ = μ.real (reflectedPrefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k a) := by
          simpa [Measure.real] using congrArg ENNReal.toReal <|
            hPairLaw.measure_mem_eq (measurableSet_firstHitTerminalBelowSet k a)
    _ ≤ μ.real (firstHitEvent Y a k ∩ {ω | a < partialSum Y n ω}) := by
          refine measureReal_mono ?_
          exact
            reflectedPrefixTailPair_preimage_firstHitTerminalBelowSet_subset_above (Y := Y) hk_le a

/-- Each first-hit layer satisfies the reflected endpoint inequality
that sums to the global reflection-principle bound. -/
private lemma firstHitLayer_reflectionBound
    (hY_iid : IsIID Y μ)
    (hY_symm : IdentDistrib (Y 0) (fun ω ↦ -Y 0 ω) μ μ)
    {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) (a : ℝ) :
    μ.real (firstHitEvent Y a k) ≤
      2 * μ.real (firstHitEvent Y a k ∩ {ω | a ≤ partialSum Y n ω}) -
        μ.real (firstHitEvent Y a k ∩ {ω | partialSum Y n ω = a}) := by
  let layerSet : Set Ω := firstHitEvent Y a k
  let geSet : Set Ω := {ω | a ≤ partialSum Y n ω}
  let ltSet : Set Ω := {ω | partialSum Y n ω < a}
  let eqSet : Set Ω := {ω | partialSum Y n ω = a}
  have hTerminalLt_null : NullMeasurableSet ltSet μ := by
    -- Proof comment: terminal threshold events are null measurable because the terminal partial
    -- sum is a.e.-measurable.
    simpa [ltSet] using
      nullMeasurableSet_lt (partialSumAEMeasurable (Y := Y) hY_iid n) aemeasurable_const
  have hTerminalEq_null : NullMeasurableSet eqSet μ := by
    -- Proof comment: the terminal equality slice is likewise null measurable.
    simpa [eqSet] using
      (partialSumAEMeasurable Y hY_iid n).aestronglyMeasurable.nullMeasurableSet_eq_fun
        aestronglyMeasurable_const
  have hSplitBelow :
      μ.real (layerSet ∩ ltSet) + μ.real (layerSet ∩ geSet) = μ.real layerSet := by
    -- Proof comment: split the layer into the terminal `< a` and `≥ a` pieces.
    have hBase :=
      MeasureTheory.measureReal_inter_add_sdiff₀ (μ := μ) (s := layerSet) hTerminalLt_null
    rw [(firstHitLayer_terminalPartition (Y := Y) (n := n) (k := k) a).1] at hBase
    simpa [layerSet, ltSet, geSet] using hBase
  have hSplitEq :
      μ.real (layerSet ∩ {ω | a < partialSum Y n ω}) + μ.real (layerSet ∩ eqSet) =
        μ.real (layerSet ∩ geSet) := by
    -- Proof comment: split the terminal `≥ a` slice into its strict-above and exact-hit pieces.
    have hBase :=
      MeasureTheory.measureReal_inter_add_sdiff₀ (μ := μ) (s := layerSet ∩ geSet) hTerminalEq_null
    rw [(firstHitLayer_terminalPartition (Y := Y) (n := n) (k := k) a).2] at hBase
    have hEqInter : layerSet ∩ geSet ∩ eqSet = layerSet ∩ eqSet := by
      ext ω
      constructor
      · rintro ⟨⟨hLayer, hGe⟩, hEq⟩
        exact ⟨hLayer, hEq⟩
      · rintro ⟨hLayer, hEq⟩
        have hGe : a ≤ partialSum Y n ω := by
          rw [hEq]
        exact ⟨⟨hLayer, hGe⟩, hEq⟩
    rw [hEqInter, add_comm] at hBase
    simpa [layerSet, geSet, eqSet] using hBase
  have hReflect :
      μ.real (layerSet ∩ ltSet) ≤ μ.real (layerSet ∩ {ω | a < partialSum Y n ω}) := by
    simpa [layerSet, ltSet] using
      firstHitLayer_reflectionBelow_le_above (Y := Y) hY_iid hY_symm hk a
  -- Proof comment: substitute the two terminal partitions and then use the reflected inequality
  -- on the strict-below slice.
  have hAboveEq :
      μ.real (layerSet ∩ {ω | a < partialSum Y n ω}) =
        μ.real (layerSet ∩ geSet) - μ.real (layerSet ∩ eqSet) := by
    linarith [hSplitEq]
  have hLayerEq :
      μ.real layerSet = μ.real (layerSet ∩ ltSet) + μ.real (layerSet ∩ geSet) := by
    linarith [hSplitBelow]
  calc
    μ.real (firstHitEvent Y a k) = μ.real layerSet := by rfl
    _ = μ.real (layerSet ∩ ltSet) + μ.real (layerSet ∩ geSet) := hLayerEq
    _ ≤ μ.real (layerSet ∩ {ω | a < partialSum Y n ω}) + μ.real (layerSet ∩ geSet) := by
          gcongr
    _ = (μ.real (layerSet ∩ geSet) - μ.real (layerSet ∩ eqSet)) +
          μ.real (layerSet ∩ geSet) := by rw [hAboveEq]
    _ = 2 * μ.real (layerSet ∩ geSet) - μ.real (layerSet ∩ eqSet) := by ring

-- Proof sketch: stop the partial-sum process at its first entrance into `[a, ∞)` before time
-- `n`, reflect the future increments using the symmetry in law `Y₀ ≈ -Y₀`, and compare the
-- reflected endpoint distribution with the events `{a ≤ Sₙ}` and `{Sₙ = a}`.
/-- Reflection principle for a zero-based i.i.d. real increment sequence with symmetric law.
For a positive real level `a`, the probability that one of the first `n` partial sums reaches
`a` is bounded by `2 P[Sₙ ≥ a] - P[Sₙ = a]`, where `Sₙ = partialSum Y n`. -/
theorem measureReal_oneSidedHitEvent_le_reflection
    (hY_iid : IsIID Y μ)
    (hY_symm : IdentDistrib (Y 0) (fun ω ↦ -Y 0 ω) μ μ)
    (n : ℕ) (a : ℝ) (ha : 0 < a) :
    μ.real (oneSidedHitEvent Y n a) ≤
      2 * μ.real {ω | a ≤ partialSum Y n ω} - μ.real {ω | partialSum Y n ω = a} := by
  let hitLayers : Finset ℕ := Finset.Icc 1 n
  let hitSet : Set Ω := oneSidedHitEvent Y n a
  let geSet : Set Ω := {ω | a ≤ partialSum Y n ω}
  let eqSet : Set Ω := {ω | partialSum Y n ω = a}
  have hGe_null : NullMeasurableSet geSet μ := by
    -- Proof comment: the terminal threshold event inherits null measurability from the terminal
    -- partial sum.
    simpa [geSet] using
      nullMeasurableSet_le aemeasurable_const (partialSumAEMeasurable (Y := Y) hY_iid n)
  have hEq_null : NullMeasurableSet eqSet μ := by
    -- Proof comment: the terminal equality event is the equality set of two a.e.-measurable
    -- functions.
    simpa [eqSet] using
      (partialSumAEMeasurable Y hY_iid n).aestronglyMeasurable.nullMeasurableSet_eq_fun
        aestronglyMeasurable_const
  have hLayerPairwise :
      Set.Pairwise (↑hitLayers) fun i j ↦
        AEDisjoint μ (firstHitEvent Y a i) (firstHitEvent Y a j) := by
    intro k hk l hl hkl
    exact (firstHitEvent_disjoint Y hk hl hkl a).aedisjoint
  have hLayerNull :
      ∀ k ∈ hitLayers, NullMeasurableSet (firstHitEvent Y a k) μ := by
    intro k hk
    exact nullMeasurableSet_firstHitEvent Y a k (fun i ↦ incrementAEMeasurable Y hY_iid i)
  have hHitMeasureSum :
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k) = μ.real hitSet := by
    -- Proof comment: the first-hit layers form a finite disjoint partition of the hit event.
    calc
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k)
        = μ.real (⋃ k ∈ hitLayers, firstHitEvent Y a k) := by
            symm
            exact MeasureTheory.measureReal_biUnion_finset₀ hLayerPairwise hLayerNull
      _ = μ.real hitSet := by
            simpa [hitLayers, hitSet] using congrArg (Measure.real (μ := μ))
              (biUnion_firstHitEvent_eq_oneSidedHitEvent Y n a)
  have hGeLayerPairwise :
      Set.Pairwise (↑hitLayers) fun i j ↦
        AEDisjoint μ (firstHitEvent Y a i ∩ geSet) (firstHitEvent Y a j ∩ geSet) := by
    intro k hk l hl hkl
    exact (Disjoint.mono Set.inter_subset_left Set.inter_subset_left <|
      firstHitEvent_disjoint Y hk hl hkl a).aedisjoint
  have hGeLayerNull :
      ∀ k ∈ hitLayers, NullMeasurableSet (firstHitEvent Y a k ∩ geSet) μ := by
    intro k hk
    exact (nullMeasurableSet_firstHitEvent Y a k (fun i ↦ incrementAEMeasurable Y hY_iid i)).inter hGe_null
  have hGeUnion :
      (⋃ k ∈ hitLayers, firstHitEvent Y a k ∩ geSet) = geSet := by
    -- Proof comment: intersect the disjoint first-hit partition with the terminal `≥ a` event,
    -- then use that every terminal `≥ a` path has already hit `a`.
    calc
      (⋃ k ∈ hitLayers, firstHitEvent Y a k ∩ geSet)
        = (⋃ k ∈ hitLayers, firstHitEvent Y a k) ∩ geSet := by
            ext ω
            constructor
            · intro hω
              simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
              rcases hω with ⟨i, hi, hiω, hgeω⟩
              exact ⟨⟨i, hi, hiω⟩, hgeω⟩
            · intro hω
              simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
              rcases hω with ⟨⟨i, hi, hiω⟩, hgeω⟩
              exact ⟨i, hi, hiω, hgeω⟩
      _ = hitSet ∩ geSet := by
            simpa [hitLayers, hitSet] using
              congrArg (fun s : Set Ω ↦ s ∩ geSet)
                (biUnion_firstHitEvent_eq_oneSidedHitEvent Y n a)
      _ = geSet := by
            apply Set.Subset.antisymm
            · exact Set.inter_subset_right
            · intro ω hω
              exact ⟨terminalGe_subset_oneSidedHitEvent Y n a ha hω, hω⟩
  have hGeMeasureSum :
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k ∩ geSet) = μ.real geSet := by
    calc
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k ∩ geSet)
        = μ.real (⋃ k ∈ hitLayers, firstHitEvent Y a k ∩ geSet) := by
            symm
            exact MeasureTheory.measureReal_biUnion_finset₀ hGeLayerPairwise hGeLayerNull
      _ = μ.real geSet := by rw [hGeUnion]
  have hEqLayerPairwise :
      Set.Pairwise (↑hitLayers) fun i j ↦
        AEDisjoint μ (firstHitEvent Y a i ∩ eqSet) (firstHitEvent Y a j ∩ eqSet) := by
    intro k hk l hl hkl
    exact (Disjoint.mono Set.inter_subset_left Set.inter_subset_left <|
      firstHitEvent_disjoint Y hk hl hkl a).aedisjoint
  have hEqLayerNull :
      ∀ k ∈ hitLayers, NullMeasurableSet (firstHitEvent Y a k ∩ eqSet) μ := by
    intro k hk
    exact (nullMeasurableSet_firstHitEvent Y a k (fun i ↦ incrementAEMeasurable Y hY_iid i)).inter hEq_null
  have hEqUnion :
      (⋃ k ∈ hitLayers, firstHitEvent Y a k ∩ eqSet) = eqSet := by
    -- Proof comment: the same partition collapse works for the exact-hit terminal slice, because
    -- equality at time `n` implies the endpoint event `a ≤ partialSum Y n`.
    calc
      (⋃ k ∈ hitLayers, firstHitEvent Y a k ∩ eqSet)
        = (⋃ k ∈ hitLayers, firstHitEvent Y a k) ∩ eqSet := by
            ext ω
            constructor
            · intro hω
              simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
              rcases hω with ⟨i, hi, hiω, heqω⟩
              exact ⟨⟨i, hi, hiω⟩, heqω⟩
            · intro hω
              simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
              rcases hω with ⟨⟨i, hi, hiω⟩, heqω⟩
              exact ⟨i, hi, hiω, heqω⟩
      _ = hitSet ∩ eqSet := by
            simpa [hitLayers, hitSet] using
              congrArg (fun s : Set Ω ↦ s ∩ eqSet)
                (biUnion_firstHitEvent_eq_oneSidedHitEvent Y n a)
      _ = eqSet := by
            apply Set.Subset.antisymm
            · exact Set.inter_subset_right
            · intro ω hω
              have hEq : partialSum Y n ω = a := by simpa [eqSet] using hω
              have hGe : a ≤ partialSum Y n ω := by rw [hEq]
              exact ⟨terminalGe_subset_oneSidedHitEvent Y n a ha hGe, hω⟩
  have hEqMeasureSum :
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k ∩ eqSet) = μ.real eqSet := by
    calc
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k ∩ eqSet)
        = μ.real (⋃ k ∈ hitLayers, firstHitEvent Y a k ∩ eqSet) := by
            symm
            exact MeasureTheory.measureReal_biUnion_finset₀ hEqLayerPairwise hEqLayerNull
      _ = μ.real eqSet := by rw [hEqUnion]
  -- Proof comment: sum the layerwise reflected bounds over the disjoint first-hit partition and
  -- collapse the two terminal sums back to the plain terminal events.
  calc
    μ.real (oneSidedHitEvent Y n a) = ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k) := by
      simpa [hitSet] using hHitMeasureSum.symm
    _ ≤ ∑ k ∈ hitLayers,
          (2 * μ.real (firstHitEvent Y a k ∩ geSet) -
            μ.real (firstHitEvent Y a k ∩ eqSet)) := by
            exact Finset.sum_le_sum fun k hk ↦
              firstHitLayer_reflectionBound (Y := Y) hY_iid hY_symm hk a
    _ = 2 * ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k ∩ geSet) -
          ∑ k ∈ hitLayers, μ.real (firstHitEvent Y a k ∩ eqSet) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 2 * μ.real geSet - μ.real eqSet := by
          rw [hGeMeasureSum, hEqMeasureSum]
    _ = 2 * μ.real {ω | a ≤ partialSum Y n ω} -
          μ.real {ω | partialSum Y n ω = a} := by
            rfl

-- Proof sketch: in the nearest-neighbor case `Y_i ∈ {-1, 0, 1}` almost surely, the first hitting
-- time of a positive integer level lands exactly at that level, so the reflected path argument
-- from the inequality case becomes exact and yields equality.
omit [IsProbabilityMeasure μ] in
/-- Identical distribution transports the `{-1, 0, 1}` support from
`Y 0` to every increment `Y i`. -/
private lemma increment_mem_negOneZeroOne_ae
    (hY_iid : IsIID Y μ)
    (hY_step_support : ∀ᵐ ω ∂μ, Y 0 ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ))
    (i : ℕ) :
    ∀ᵐ ω ∂μ, Y i ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
  have hSet : MeasurableSet ({(-1 : ℝ), 0, 1} : Set ℝ) := by
    -- Proof comment: the three-point support set is finite, hence measurable.
    simp
  -- Proof comment: identical distribution transports the almost-sure support of `Y 0` to `Y i`.
  exact (hY_iid.identDistrib 0 i).ae_mem_snd hSet hY_step_support

omit [IsProbabilityMeasure μ] in
/-- Almost every sample point has all increments in a fixed finite
prefix inside `{-1, 0, 1}`. -/
private lemma prefixIncrements_mem_negOneZeroOne_ae
    (hY_iid : IsIID Y μ)
    (hY_step_support : ∀ᵐ ω ∂μ, Y 0 ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ))
    (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range k, Y i ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
  induction k with
  | zero =>
      -- Proof comment: the empty prefix imposes no coordinate conditions.
      refine Filter.Eventually.of_forall fun ω i hi ↦ ?_
      simp at hi
  | succ k hk =>
      -- Proof comment: append the almost sure support statement for the new last increment to the
      -- induction hypothesis on the shorter prefix.
      filter_upwards [hk, increment_mem_negOneZeroOne_ae (Y := Y) hY_iid hY_step_support k] with
        ω hPrefix hkLast i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) with rfl | hi_lt
      · simpa using hkLast
      · exact hPrefix i (Finset.mem_range.mpr hi_lt)

omit [MeasurableSpace Ω] in
/-- If the first `k` increments lie in `{-1, 0, 1}`, then the `k`th
partial sum is an integer. -/
private lemma partialSum_eq_intCast_of_stepPrefix {k : ℕ} {ω : Ω}
    (hSteps : ∀ i ∈ Finset.range k, Y i ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ)) :
    ∃ z : ℤ, partialSum Y k ω = z := by
  induction k with
  | zero =>
      -- Proof comment: the empty partial sum is the integer `0`.
      refine ⟨0, ?_⟩
      simp [partialSum]
  | succ k hk =>
      -- Proof comment: append the last step, which is one of `-1`, `0`, or `1`, to the integer
      -- representation of the shorter partial sum.
      have hPrefix : ∀ i ∈ Finset.range k, Y i ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
        intro i hi
        exact hSteps i (Finset.mem_range.mpr <|
          lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k))
      obtain ⟨z, hz⟩ := hk hPrefix
      have hLast :
          Y k ω = (-1 : ℝ) ∨ Y k ω = 0 ∨ Y k ω = 1 := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hSteps k (by simp)
      rcases hLast with hLast | hLast
      · refine ⟨z - 1, ?_⟩
        calc
          partialSum Y (k + 1) ω = partialSum Y k ω + Y k ω := by
            simp [partialSum, Finset.sum_range_succ]
          _ = (z : ℝ) + (-1 : ℝ) := by rw [hz, hLast]
          _ = ((z - 1 : ℤ) : ℝ) := by norm_num [sub_eq_add_neg]
      · rcases hLast with hLast | hLast
        · refine ⟨z, ?_⟩
          calc
            partialSum Y (k + 1) ω = partialSum Y k ω + Y k ω := by
              simp [partialSum, Finset.sum_range_succ]
            _ = (z : ℝ) + 0 := by rw [hz, hLast]
            _ = (z : ℝ) := by ring
        · refine ⟨z + 1, ?_⟩
          calc
            partialSum Y (k + 1) ω = partialSum Y k ω + Y k ω := by
              simp [partialSum, Finset.sum_range_succ]
            _ = (z : ℝ) + 1 := by rw [hz, hLast]
            _ = ((z + 1 : ℤ) : ℝ) := by norm_num

omit [MeasurableSpace Ω] in
/-- With `{-1, 0, 1}` increments, the first hit of a positive integer
level lands exactly on that level. -/
private lemma firstHitLayer_eq_natLevel_of_steps
    {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) {a : ℕ} (ha : 0 < a) {ω : Ω}
    (hSteps : ∀ i ∈ Finset.range k, Y i ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ))
    (hLayer : ω ∈ firstHitEvent Y (a : ℝ) k) :
    partialSum Y k ω = (a : ℝ) := by
  rcases k with _ | k
  · cases (Nat.not_lt_zero _ (Finset.mem_Icc.mp hk).1)
  · -- Proof comment: compare the last jump with the previous integer-valued partial sum.
    have hsum : partialSum Y (k + 1) ω = partialSum Y k ω + Y k ω := by
      simp [partialSum, Finset.sum_range_succ]
    have hPrevLt : partialSum Y k ω < a := by
      by_cases hk_zero : k = 0
      · subst hk_zero
        simpa [partialSum] using (show (0 : ℝ) < a by exact_mod_cast ha)
      · have hk_pos : 0 < k := Nat.pos_iff_ne_zero.mpr hk_zero
        exact hLayer.1 k (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩)
    have hPrefix :
        ∀ i ∈ Finset.range k, Y i ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
      intro i hi
      exact hSteps i (Finset.mem_range.mpr <|
        lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k))
    obtain ⟨z, hz⟩ := partialSum_eq_intCast_of_stepPrefix (Y := Y) hPrefix
    have hLast :
        Y k ω = (-1 : ℝ) ∨ Y k ω = 0 ∨ Y k ω = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hSteps k (by simp)
    rcases hLast with hLast | hLast
    · -- Proof comment: a final step of `-1` keeps the terminal sum below `a`, contradicting the
      -- hitting condition.
      have hImpossible : partialSum Y (k + 1) ω < a := by
        rw [hsum, hLast]
        linarith
      exact (not_lt_of_ge hLayer.2 hImpossible).elim
    · rcases hLast with hLast | hLast
      · -- Proof comment: a final step of `0` also leaves the terminal sum below `a`.
        have hImpossible : partialSum Y (k + 1) ω < a := by
          rw [hsum, hLast]
          linarith
        exact (not_lt_of_ge hLayer.2 hImpossible).elim
      · -- Proof comment: the final step must therefore be `1`, and the previous partial sum is an
        -- integer at least `a - 1` and strictly below `a`, hence exactly `a - 1`.
        have hz_lt : z < a := by
          exact_mod_cast (show (z : ℝ) < a by simpa [hz] using hPrevLt)
        have ha_le : (a : ℤ) ≤ z + 1 := by
          exact_mod_cast (show (a : ℝ) ≤ (z : ℝ) + 1 by simpa [hsum, hz, hLast] using hLayer.2)
        have hz_plus : z + 1 = a := by
          omega
        calc
          partialSum Y (k + 1) ω = (z : ℝ) + 1 := by rw [hsum, hz, hLast]
          _ = ((z + 1 : ℤ) : ℝ) := by norm_num
          _ = (a : ℝ) := by exact_mod_cast hz_plus

/-- Almost every path in a first-hit layer of a positive integer level
hits that level exactly. -/
private lemma firstHitLayer_eq_natLevel_ae_of_steps
    (hY_iid : IsIID Y μ)
    (hY_step_support : ∀ᵐ ω ∂μ, Y 0 ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ))
    {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) (a : ℕ) (ha : 0 < a) :
    ∀ᵐ ω ∂μ, ω ∈ firstHitEvent Y (a : ℝ) k → partialSum Y k ω = (a : ℝ) := by
  -- Proof comment: on the almost-sure event where the first `k` increments all lie in
  -- `{-1, 0, 1}`, the deterministic exact-hit lemma applies pointwise on the first-hit layer.
  filter_upwards [prefixIncrements_mem_negOneZeroOne_ae (Y := Y) hY_iid hY_step_support k] with
    ω hSteps hLayer
  exact firstHitLayer_eq_natLevel_of_steps (Y := Y) hk ha hSteps hLayer

/-- In the `{-1, 0, 1}` case, reflecting the tail of a fixed first-hit
layer matches the strict-above and strict-below endpoint events exactly. -/
private lemma firstHitLayer_reflectionBelow_eq_above_of_steps
    (hY_iid : IsIID Y μ)
    (hY_symm : IdentDistrib (Y 0) (fun ω ↦ -Y 0 ω) μ μ)
    (hY_step_support : ∀ᵐ ω ∂μ, Y 0 ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ))
    {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) (a : ℕ) (ha : 0 < a) :
    μ.real (firstHitEvent Y (a : ℝ) k ∩ {ω | partialSum Y n ω < a}) =
      μ.real (firstHitEvent Y (a : ℝ) k ∩ {ω | (a : ℝ) < partialSum Y n ω}) := by
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hPairLaw :
      IdentDistrib (prefixTailPair (Y := Y) n k) (reflectedPrefixTailPair (Y := Y) n k) μ μ :=
    prefixTailSumPair_identDistrib_reflect (Y := Y) hY_iid hY_symm hk_le
  have hReflectedMem :
      ∀ᵐ ω ∂μ,
        ω ∈ reflectedPrefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k (a : ℝ) ↔
          ω ∈ firstHitEvent Y (a : ℝ) k ∩ {ω | (a : ℝ) < partialSum Y n ω} := by
    -- Proof comment: on the a.e. event where the first hit lands exactly at the integer level,
    -- the forward and reverse reflected endpoint transports become equivalent.
    filter_upwards
      [firstHitLayer_eq_natLevel_ae_of_steps (Y := Y) hY_iid hY_step_support hk a ha] with
        ω hExact
    constructor
    · intro hω
      exact
        reflectedPrefixTailPair_preimage_firstHitTerminalBelowSet_subset_above
          (Y := Y) hk_le (a : ℝ) hω
    · intro hω
      exact above_mem_reflected_preimage_of_exact_hit
        (Y := Y) hk_le hω.1 (hExact hω.1) hω.2
  -- Proof comment: compare both endpoint events through the reflected pair-space event and then
  -- upgrade the inclusion to equality using the exact-hit lemma above.
  calc
    μ.real (firstHitEvent Y (a : ℝ) k ∩ {ω | partialSum Y n ω < a}) =
        μ.real (prefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k (a : ℝ)) := by
          rw [prefixTailPair_preimage_firstHitTerminalBelowSet (Y := Y) hk_le (a : ℝ)]
    _ = μ.real (reflectedPrefixTailPair (Y := Y) n k ⁻¹' firstHitTerminalBelowSet k (a : ℝ)) := by
          simpa [Measure.real] using congrArg ENNReal.toReal <|
            hPairLaw.measure_mem_eq (measurableSet_firstHitTerminalBelowSet k (a : ℝ))
    _ = μ.real (firstHitEvent Y (a : ℝ) k ∩ {ω | (a : ℝ) < partialSum Y n ω}) := by
          apply MeasureTheory.measureReal_congr
          filter_upwards [hReflectedMem] with ω hω
          exact propext hω

/-- In the `{-1,0,1}` case, each first-hit layer satisfies the exact
reflected endpoint identity that sums to the equality version of the reflection principle. -/
private lemma firstHitLayer_reflectionEqBound_of_steps
    (hY_iid : IsIID Y μ)
    (hY_symm : IdentDistrib (Y 0) (fun ω ↦ -Y 0 ω) μ μ)
    (hY_step_support : ∀ᵐ ω ∂μ, Y 0 ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ))
    {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) (a : ℕ) (ha : 0 < a) :
    μ.real (firstHitEvent Y (a : ℝ) k) =
      2 * μ.real (firstHitEvent Y (a : ℝ) k ∩ {ω | (a : ℝ) ≤ partialSum Y n ω}) -
        μ.real (firstHitEvent Y (a : ℝ) k ∩ {ω | partialSum Y n ω = (a : ℝ)}) := by
  let layerSet : Set Ω := firstHitEvent Y (a : ℝ) k
  let geSet : Set Ω := {ω | (a : ℝ) ≤ partialSum Y n ω}
  let ltSet : Set Ω := {ω | partialSum Y n ω < a}
  let eqSet : Set Ω := {ω | partialSum Y n ω = (a : ℝ)}
  have hTerminalLt_null : NullMeasurableSet ltSet μ := by
    -- Proof comment: the terminal `< a` event is null measurable.
    simpa [ltSet] using
      nullMeasurableSet_lt (partialSumAEMeasurable (Y := Y) hY_iid n) aemeasurable_const
  have hTerminalEq_null : NullMeasurableSet eqSet μ := by
    -- Proof comment: the terminal exact-hit event is null measurable as an equality set.
    simpa [eqSet] using
      (partialSumAEMeasurable Y hY_iid n).aestronglyMeasurable.nullMeasurableSet_eq_fun
        aestronglyMeasurable_const
  have hSplitBelow :
      μ.real (layerSet ∩ ltSet) + μ.real (layerSet ∩ geSet) = μ.real layerSet := by
    have hBase :=
      MeasureTheory.measureReal_inter_add_sdiff₀ (μ := μ) (s := layerSet) hTerminalLt_null
    rw [(firstHitLayer_terminalPartition (Y := Y) (n := n) (k := k) (a : ℝ)).1] at hBase
    simpa [layerSet, ltSet, geSet] using hBase
  have hSplitEq :
      μ.real (layerSet ∩ {ω | (a : ℝ) < partialSum Y n ω}) + μ.real (layerSet ∩ eqSet) =
        μ.real (layerSet ∩ geSet) := by
    have hBase :=
      MeasureTheory.measureReal_inter_add_sdiff₀ (μ := μ) (s := layerSet ∩ geSet) hTerminalEq_null
    rw [(firstHitLayer_terminalPartition (Y := Y) (n := n) (k := k) (a : ℝ)).2] at hBase
    have hEqInter : layerSet ∩ geSet ∩ eqSet = layerSet ∩ eqSet := by
      ext ω
      constructor
      · rintro ⟨⟨hLayer, hGe⟩, hEq⟩
        exact ⟨hLayer, hEq⟩
      · rintro ⟨hLayer, hEq⟩
        have hGe : (a : ℝ) ≤ partialSum Y n ω := by
          rw [hEq]
        exact ⟨⟨hLayer, hGe⟩, hEq⟩
    rw [hEqInter, add_comm] at hBase
    simpa [layerSet, geSet, eqSet] using hBase
  have hReflect :
      μ.real (layerSet ∩ ltSet) =
        μ.real (layerSet ∩ {ω | (a : ℝ) < partialSum Y n ω}) := by
    simpa [layerSet, ltSet] using
      firstHitLayer_reflectionBelow_eq_above_of_steps
        (Y := Y) hY_iid hY_symm hY_step_support hk a ha
  have hAboveEq :
      μ.real (layerSet ∩ {ω | (a : ℝ) < partialSum Y n ω}) =
        μ.real (layerSet ∩ geSet) - μ.real (layerSet ∩ eqSet) := by
    linarith [hSplitEq]
  have hLayerEq :
      μ.real layerSet = μ.real (layerSet ∩ ltSet) + μ.real (layerSet ∩ geSet) := by
    linarith [hSplitBelow]
  -- Proof comment: substitute the exact reflected equality on the strict-below slice and the same
  -- terminal partition algebra as in the inequality case.
  calc
    μ.real (firstHitEvent Y (a : ℝ) k) = μ.real layerSet := by rfl
    _ = μ.real (layerSet ∩ ltSet) + μ.real (layerSet ∩ geSet) := hLayerEq
    _ = μ.real (layerSet ∩ {ω | (a : ℝ) < partialSum Y n ω}) +
          μ.real (layerSet ∩ geSet) := by rw [hReflect]
    _ = (μ.real (layerSet ∩ geSet) - μ.real (layerSet ∩ eqSet)) +
          μ.real (layerSet ∩ geSet) := by rw [hAboveEq]
    _ = 2 * μ.real (layerSet ∩ geSet) - μ.real (layerSet ∩ eqSet) := by ring

/-- For i.i.d. real increments with symmetric law supported almost surely on `{-1, 0, 1}`,
the probability of hitting a positive integer level `a` by time `n` equals twice the
probability of finishing at or above `a` minus the probability of finishing exactly at `a`. -/
theorem measureReal_oneSidedHitEvent_eq_of_unit_steps
    (hY_iid : IsIID Y μ)
    (hY_symm : IdentDistrib (Y 0) (fun ω ↦ -Y 0 ω) μ μ)
    (hY_step_support : ∀ᵐ ω ∂μ, Y 0 ω ∈ ({(-1 : ℝ), 0, 1} : Set ℝ))
    (n : ℕ) (a : ℕ) (ha : 0 < a) :
    μ.real (oneSidedHitEvent Y n a) =
      2 * μ.real {ω | (a : ℝ) ≤ partialSum Y n ω} -
        μ.real {ω | partialSum Y n ω = (a : ℝ)} := by
  let hitLayers : Finset ℕ := Finset.Icc 1 n
  let hitSet : Set Ω := oneSidedHitEvent Y n (a : ℝ)
  let geSet : Set Ω := {ω | (a : ℝ) ≤ partialSum Y n ω}
  let eqSet : Set Ω := {ω | partialSum Y n ω = (a : ℝ)}
  have hGe_null : NullMeasurableSet geSet μ := by
    -- Proof comment: the terminal threshold event remains null measurable in the step-supported
    -- branch.
    simpa [geSet] using
      nullMeasurableSet_le aemeasurable_const (partialSumAEMeasurable (Y := Y) hY_iid n)
  have hEq_null : NullMeasurableSet eqSet μ := by
    -- Proof comment: the terminal exact-hit slice is again an equality event for the terminal
    -- partial sum.
    simpa [eqSet] using
      (partialSumAEMeasurable Y hY_iid n).aestronglyMeasurable.nullMeasurableSet_eq_fun
        aestronglyMeasurable_const
  have hLayerPairwise :
      Set.Pairwise (↑hitLayers) fun i j ↦
        AEDisjoint μ (firstHitEvent Y (a : ℝ) i) (firstHitEvent Y (a : ℝ) j) := by
    intro k hk l hl hkl
    exact (firstHitEvent_disjoint Y hk hl hkl (a : ℝ)).aedisjoint
  have hLayerNull :
      ∀ k ∈ hitLayers, NullMeasurableSet (firstHitEvent Y (a : ℝ) k) μ := by
    intro k hk
    exact nullMeasurableSet_firstHitEvent Y (a : ℝ) k (fun i ↦ incrementAEMeasurable Y hY_iid i)
  have hHitMeasureSum :
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k) = μ.real hitSet := by
    calc
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k)
        = μ.real (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k) := by
            symm
            exact MeasureTheory.measureReal_biUnion_finset₀ hLayerPairwise hLayerNull
      _ = μ.real hitSet := by
            simpa [hitLayers, hitSet] using congrArg (Measure.real (μ := μ))
              (biUnion_firstHitEvent_eq_oneSidedHitEvent Y n (a : ℝ))
  have hGeLayerPairwise :
      Set.Pairwise (↑hitLayers) fun i j ↦
        AEDisjoint μ (firstHitEvent Y (a : ℝ) i ∩ geSet)
          (firstHitEvent Y (a : ℝ) j ∩ geSet) := by
    intro k hk l hl hkl
    exact (Disjoint.mono Set.inter_subset_left Set.inter_subset_left <|
      firstHitEvent_disjoint Y hk hl hkl (a : ℝ)).aedisjoint
  have hGeLayerNull :
      ∀ k ∈ hitLayers, NullMeasurableSet (firstHitEvent Y (a : ℝ) k ∩ geSet) μ := by
    intro k hk
    exact (nullMeasurableSet_firstHitEvent Y (a : ℝ) k (fun i ↦ incrementAEMeasurable Y hY_iid i)).inter hGe_null
  have hGeUnion :
      (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k ∩ geSet) = geSet := by
    calc
      (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k ∩ geSet)
        = (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k) ∩ geSet := by
            ext ω
            constructor
            · intro hω
              simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
              rcases hω with ⟨i, hi, hiω, hgeω⟩
              exact ⟨⟨i, hi, hiω⟩, hgeω⟩
            · intro hω
              simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
              rcases hω with ⟨⟨i, hi, hiω⟩, hgeω⟩
              exact ⟨i, hi, hiω, hgeω⟩
      _ = hitSet ∩ geSet := by
            simpa [hitLayers, hitSet] using
              congrArg (fun s : Set Ω ↦ s ∩ geSet)
                (biUnion_firstHitEvent_eq_oneSidedHitEvent Y n (a : ℝ))
      _ = geSet := by
            apply Set.Subset.antisymm
            · exact Set.inter_subset_right
            · intro ω hω
              exact ⟨terminalGe_subset_oneSidedHitEvent Y n (a : ℝ)
                (by exact_mod_cast ha) hω, hω⟩
  have hGeMeasureSum :
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k ∩ geSet) = μ.real geSet := by
    calc
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k ∩ geSet)
        = μ.real (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k ∩ geSet) := by
            symm
            exact MeasureTheory.measureReal_biUnion_finset₀ hGeLayerPairwise hGeLayerNull
      _ = μ.real geSet := by rw [hGeUnion]
  have hEqLayerPairwise :
      Set.Pairwise (↑hitLayers) fun i j ↦
        AEDisjoint μ (firstHitEvent Y (a : ℝ) i ∩ eqSet)
          (firstHitEvent Y (a : ℝ) j ∩ eqSet) := by
    intro k hk l hl hkl
    exact (Disjoint.mono Set.inter_subset_left Set.inter_subset_left <|
      firstHitEvent_disjoint Y hk hl hkl (a : ℝ)).aedisjoint
  have hEqLayerNull :
      ∀ k ∈ hitLayers, NullMeasurableSet (firstHitEvent Y (a : ℝ) k ∩ eqSet) μ := by
    intro k hk
    exact (nullMeasurableSet_firstHitEvent Y (a : ℝ) k (fun i ↦ incrementAEMeasurable Y hY_iid i)).inter hEq_null
  have hEqUnion :
      (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k ∩ eqSet) = eqSet := by
    calc
      (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k ∩ eqSet)
        = (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k) ∩ eqSet := by
            ext ω
            constructor
            · intro hω
              simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
              rcases hω with ⟨i, hi, hiω, heqω⟩
              exact ⟨⟨i, hi, hiω⟩, heqω⟩
            · intro hω
              simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
              rcases hω with ⟨⟨i, hi, hiω⟩, heqω⟩
              exact ⟨i, hi, hiω, heqω⟩
      _ = hitSet ∩ eqSet := by
            simpa [hitLayers, hitSet] using
              congrArg (fun s : Set Ω ↦ s ∩ eqSet)
                (biUnion_firstHitEvent_eq_oneSidedHitEvent Y n (a : ℝ))
      _ = eqSet := by
            apply Set.Subset.antisymm
            · exact Set.inter_subset_right
            · intro ω hω
              have hEq : partialSum Y n ω = (a : ℝ) := by simpa [eqSet] using hω
              have hGe : (a : ℝ) ≤ partialSum Y n ω := by rw [hEq]
              exact ⟨terminalGe_subset_oneSidedHitEvent Y n (a : ℝ)
                (by exact_mod_cast ha) hGe, hω⟩
  have hEqMeasureSum :
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k ∩ eqSet) = μ.real eqSet := by
    calc
      ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k ∩ eqSet)
        = μ.real (⋃ k ∈ hitLayers, firstHitEvent Y (a : ℝ) k ∩ eqSet) := by
            symm
            exact MeasureTheory.measureReal_biUnion_finset₀ hEqLayerPairwise hEqLayerNull
      _ = μ.real eqSet := by rw [hEqUnion]
  -- Proof comment: sum the exact layerwise reflection identities over the disjoint partition and
  -- collapse the resulting terminal sums as in the inequality case.
  calc
    μ.real (oneSidedHitEvent Y n a) = ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k) := by
      simpa [hitSet] using hHitMeasureSum.symm
    _ = ∑ k ∈ hitLayers,
          (2 * μ.real (firstHitEvent Y (a : ℝ) k ∩ geSet) -
            μ.real (firstHitEvent Y (a : ℝ) k ∩ eqSet)) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            exact firstHitLayer_reflectionEqBound_of_steps
              (Y := Y) hY_iid hY_symm hY_step_support hk a ha
    _ = 2 * ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k ∩ geSet) -
          ∑ k ∈ hitLayers, μ.real (firstHitEvent Y (a : ℝ) k ∩ eqSet) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 2 * μ.real geSet - μ.real eqSet := by
          rw [hGeMeasureSum, hEqMeasureSum]
    _ = 2 * μ.real {ω | (a : ℝ) ≤ partialSum Y n ω} -
          μ.real {ω | partialSum Y n ω = (a : ℝ)} := by
            rfl

end

end ProbabilityTheory
