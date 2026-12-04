/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Entropy.Generator
import ReasLib.Probability.Entropy.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy of rotations of the unit circle

Rotations with rational angle have a positive iterate equal to the identity,
so their Kolmogorov–Sinai entropy is zero. For an irrational angle, the
partition into two half-circles generates the measurable space. Its length-`n`
block partition has at most `2 * n` atoms, which bounds the normalized
entropy by `log (2 * n) / n` and gives zero Kolmogorov–Sinai entropy for
normalized circle volume.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory MeasurableFinpartition
open scoped ProbabilityTheory BigOperators Topology

noncomputable section

namespace UnitAddCircle

/-- Standard volume on the unit additive circle has total mass one. -/
instance instIsProbabilityMeasureVolume : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The half-circle corresponding to the interval `[1 / 2, 1)` in the `[0,1)` model. -/
noncomputable def rightHalf : Set UnitAddCircle :=
  (fun x : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) ⁻¹' Set.Ico (1 / 2 : ℝ) 1

/-- The right half-circle is a measurable preimage of the half-open chart interval. -/
theorem measurableSet_rightHalf : MeasurableSet rightHalf := by
  exact (MeasurableSet.preimage measurableSet_Ico
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable))

/-- The right half-circle as a measurable set. -/
private noncomputable def unitAddCircleRightHalfSet :
    Subtype (MeasurableSet : Set UnitAddCircle → Prop) :=
  ⟨rightHalf, measurableSet_rightHalf⟩

/-- The complement of the right half-circle as a measurable set. -/
private noncomputable def unitAddCircleLeftHalfSet :
    Subtype (MeasurableSet : Set UnitAddCircle → Prop) :=
  ⟨rightHalfᶜ, measurableSet_rightHalf.compl⟩

/-- The two-atom partition of `AddCircle 1` into the left and right half-circles. -/
noncomputable def halfPartition : MeasurableFinpartition UnitAddCircle := by
  classical
  refine Finpartition.ofErase {unitAddCircleRightHalfSet, unitAddCircleLeftHalfSet} ?_ ?_
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr ?_
    intro a ha b hb hab
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · intro s hs_right hs_left x hx
      exact (hs_left hx) (hs_right hx)
    · intro s hs_left hs_right x hx
      exact (hs_left hx) (hs_right hx)
    · exact (hab rfl).elim
  · ext x
    simp [unitAddCircleRightHalfSet, unitAddCircleLeftHalfSet, Finset.sup_insert,
      Finset.sup_singleton]

/-- The right half-circle contains the chart point `3 / 4`. -/
private theorem unitAddCircleRightHalf_nonempty : rightHalf.Nonempty := by
  let x : Set.Ico (0 : ℝ) 1 := ⟨3 / 4, by constructor <;> norm_num⟩
  refine ⟨((x : ℝ) : UnitAddCircle), ?_⟩
  -- Proof comment: in the `[0,1)` chart, `3 / 4` lands inside the right half-interval.
  rw [rightHalf, Set.mem_preimage, AddCircle.coe_equivIco_mk_apply]
  rw [div_one, Int.fract_eq_self.mpr x.2, mul_one]
  simpa [x] using (show ((x : ℝ) : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 by constructor <;> norm_num)

/-- The left half-circle contains the chart point `1 / 4`. -/
private theorem unitAddCircleLeftHalf_nonempty : (rightHalfᶜ : Set UnitAddCircle).Nonempty := by
  let x : Set.Ico (0 : ℝ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩
  refine ⟨((x : ℝ) : UnitAddCircle), ?_⟩
  -- Proof comment: in the same chart, `1 / 4` stays outside the right half-interval.
  rw [Set.mem_compl_iff, rightHalf, Set.mem_preimage, AddCircle.coe_equivIco_mk_apply]
  rw [div_one, Int.fract_eq_self.mpr x.2, mul_one]
  simpa [x] using (show ((x : ℝ) : ℝ) ∉ Set.Ico (1 / 2 : ℝ) 1 by
    intro hx
    linarith [hx.1, hx.2])

/-- The right-half atom survives the `ofErase` construction. -/
private theorem unitAddCircleRightHalfSet_ne_bot :
    unitAddCircleRightHalfSet ≠ (⊥ : Subtype (MeasurableSet : Set UnitAddCircle → Prop)) := by
  intro hEq
  rcases unitAddCircleRightHalf_nonempty with ⟨x, hx⟩
  have hset : rightHalf = (∅ : Set UnitAddCircle) := by
    simpa [unitAddCircleRightHalfSet] using congrArg Subtype.val hEq
  simpa [hset] using hx

/-- The left-half atom also survives the `ofErase` construction. -/
private theorem unitAddCircleLeftHalfSet_ne_bot :
    unitAddCircleLeftHalfSet ≠ (⊥ : Subtype (MeasurableSet : Set UnitAddCircle → Prop)) := by
  intro hEq
  rcases unitAddCircleLeftHalf_nonempty with ⟨x, hx⟩
  have hset : rightHalfᶜ = (∅ : Set UnitAddCircle) := by
    simpa [unitAddCircleLeftHalfSet] using congrArg Subtype.val hEq
  simpa [hset] using hx

/-- The left and right half atoms are distinct. -/
private theorem unitAddCircleLeftHalfSet_ne_rightHalfSet :
    unitAddCircleLeftHalfSet ≠ unitAddCircleRightHalfSet := by
  intro hEq
  have hcompl : rightHalfᶜ = rightHalf := by
    simpa [unitAddCircleLeftHalfSet, unitAddCircleRightHalfSet] using congrArg Subtype.val hEq
  rcases unitAddCircleRightHalf_nonempty with ⟨x, hx⟩
  have hxCompl : x ∈ rightHalfᶜ := by
    simpa [hcompl] using hx
  exact hxCompl hx

/-- The right-half atom appears among the parts of the canonical
two-piece partition. -/
private theorem unitAddCircleRightHalf_mem_parts :
    unitAddCircleRightHalfSet ∈ halfPartition.parts := by
  -- Proof comment: `Finpartition.ofErase` keeps the right half because it is not empty.
  simp [halfPartition, unitAddCircleRightHalfSet_ne_bot]

/-- The left-half atom also appears among the parts of the canonical
two-piece partition. -/
private theorem unitAddCircleLeftHalf_mem_parts :
    unitAddCircleLeftHalfSet ∈ halfPartition.parts := by
  -- Proof comment: the complementary half survives for the same reason.
  simp [halfPartition, unitAddCircleRightHalfSet_ne_bot,
    unitAddCircleLeftHalfSet_ne_bot]

/-- Every atom of the half partition is either the right or the left
half-circle. -/
private theorem eq_right_or_left_of_mem_unitAddCircleHalfPartition_parts
    {A : Subtype (MeasurableSet : Set UnitAddCircle → Prop)}
    (hA : A ∈ halfPartition.parts) :
    A = unitAddCircleRightHalfSet ∨ A = unitAddCircleLeftHalfSet := by
  -- Proof comment: `halfPartition` is exactly the two surviving halves after
  -- erasing the empty set.
  have hA' :
      A ≠ (⊥ : Subtype (MeasurableSet : Set UnitAddCircle → Prop)) ∧
        (A = unitAddCircleRightHalfSet ∨ A = unitAddCircleLeftHalfSet) := by
    simpa [halfPartition, unitAddCircleRightHalfSet_ne_bot,
      unitAddCircleLeftHalfSet_ne_bot] using hA
  exact hA'.2

/-- A measurable subset of the unit circle is an atom of the half partition exactly when
its underlying set is the right half-circle or its complement. -/
theorem mem_parts_halfPartition_iff
    (A : Subtype (MeasurableSet : Set UnitAddCircle → Prop)) :
    A ∈ halfPartition.parts ↔ (A : Set UnitAddCircle) = rightHalf ∨
      (A : Set UnitAddCircle) = rightHalfᶜ := by
  constructor
  · intro hA
    rcases eq_right_or_left_of_mem_unitAddCircleHalfPartition_parts hA with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · rw [show A = unitAddCircleRightHalfSet from Subtype.ext h]
      exact unitAddCircleRightHalf_mem_parts
    · rw [show A = unitAddCircleLeftHalfSet from Subtype.ext h]
      exact unitAddCircleLeftHalf_mem_parts

/-- Label the two half-partition atoms by `Bool`, with `true` for the
right half and `false` for the left half. -/
noncomputable def halfPartitionAtomToBool
    (A : halfPartition.parts) : Bool :=
  if (A : Subtype (MeasurableSet : Set UnitAddCircle → Prop)) = unitAddCircleRightHalfSet
    then true
    else false

/-- The right-half atom is labeled by `true`. -/
private theorem unitAddCircleHalfPartitionAtomToBool_right :
    halfPartitionAtomToBool
        ⟨unitAddCircleRightHalfSet, unitAddCircleRightHalf_mem_parts⟩ = true := by
  -- Proof comment: the defining `if` takes the right-half branch on the right-half atom itself.
  simp [halfPartitionAtomToBool]

/-- The left-half atom is labeled by `false`. -/
private theorem unitAddCircleHalfPartitionAtomToBool_left :
    halfPartitionAtomToBool
        ⟨unitAddCircleLeftHalfSet, unitAddCircleLeftHalf_mem_parts⟩ = false := by
  -- Proof comment: the left-half atom is distinct from the right-half atom.
  simp [halfPartitionAtomToBool, unitAddCircleLeftHalfSet_ne_rightHalfSet]

/-- The Boolean atom label is injective on the two-half partition. -/
theorem halfPartitionAtomToBool_injective :
    Function.Injective halfPartitionAtomToBool := by
  intro A B hAB
  rcases eq_right_or_left_of_mem_unitAddCircleHalfPartition_parts A.2 with hA | hA
  · rcases eq_right_or_left_of_mem_unitAddCircleHalfPartition_parts B.2 with hB | hB
    · exact Subtype.ext (hA.trans hB.symm)
    · have : true = false := by
        simpa [hA, hB, halfPartitionAtomToBool,
          unitAddCircleLeftHalfSet_ne_rightHalfSet] using hAB
      cases this
  · rcases eq_right_or_left_of_mem_unitAddCircleHalfPartition_parts B.2 with hB | hB
    · have : false = true := by
        simpa [hA, hB, halfPartitionAtomToBool,
          unitAddCircleLeftHalfSet_ne_rightHalfSet] using hAB
      cases this
    · exact Subtype.ext (hA.trans hB.symm)

/-- The Boolean label of the atom containing a circle point is true exactly on the right half. -/
theorem halfPartitionAtomToBool_toSimpleFunc_eq_true_iff (z : UnitAddCircle) :
    halfPartitionAtomToBool (halfPartition.toSimpleFunc z) = true ↔ z ∈ rightHalf := by
  classical
  have hiff :
      z ∈ rightHalf ↔
        ↑(halfPartition.toSimpleFunc z) = unitAddCircleRightHalfSet := by
    constructor
    · intro hy
      exact congrArg Subtype.val <|
        (mem_atom_iff_toSimpleFunc_eq halfPartition
          (A := ⟨unitAddCircleRightHalfSet, unitAddCircleRightHalf_mem_parts⟩) (ω := z)).mp <|
          by simpa [unitAddCircleRightHalfSet] using hy
    · intro hEq
      exact (mem_atom_iff_toSimpleFunc_eq halfPartition
        (A := ⟨unitAddCircleRightHalfSet, unitAddCircleRightHalf_mem_parts⟩) (ω := z)).mpr <|
          by
            apply Subtype.ext
            exact hEq
  simpa [halfPartitionAtomToBool] using hiff.symm

/-- Relabel a block word over half-partition atoms coordinatewise by
the corresponding Boolean word. -/
@[expose] def halfPartitionWordLabel (n : ℕ+) :
    (Fin n → halfPartition.parts) → (Fin n → Bool) :=
  fun w i ↦ halfPartitionAtomToBool (w i)

/-- Coordinatewise Boolean relabeling of half-partition words is
injective. -/
theorem halfPartitionWordLabel_injective (n : ℕ+) :
    Function.Injective (halfPartitionWordLabel n) := by
  intro u v huv
  funext i
  exact halfPartitionAtomToBool_injective (congrFun huv i)

/-- The finite Boolean itinerary records visits to the right half-circle. -/
private noncomputable def unitAddCircleHalfBlockCode
    (r : ℝ) (n : ℕ+) (x : UnitAddCircle) : Fin n → Bool := by
  classical
  exact fun i ↦ if ((((· + (r : UnitAddCircle)))^[i]) x ∈ rightHalf) then true else false

/-- A chart point `t ∈ [0, 1)` lies in the right half-circle exactly
when `t ∈ [1 / 2, 1)`. -/
theorem coe_mem_rightHalf_iff
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (((t : ℝ) : UnitAddCircle) ∈ rightHalf) ↔ t ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  -- Proof comment: on the concrete `[0, 1)` chart, `AddCircle.equivIco` returns `t` itself.
  rw [rightHalf, Set.mem_preimage, AddCircle.coe_equivIco_mk_apply]
  simpa [Int.fract_eq_self.mpr ht]

/-- The `[0,1)` chart of the `i`th iterate of the rotation starting at
`x` is the fractional part of `x + i * r`. -/
private theorem unitAddCircleRotation_iterate_eq_chartFract
    (r : ℝ) (i : ℕ) (x : Set.Ico (0 : ℝ) 1) :
    (AddCircle.equivIco (1 : ℝ) 0 ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[i])
      ((x : ℝ) : UnitAddCircle)) : UnitAddCircle) : ℝ) =
      Int.fract ((x : ℝ) + i * r) := by
  have hiter :
      ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[i]) ((x : ℝ) : UnitAddCircle))) =
        (((x : ℝ) : UnitAddCircle) + i • (r : UnitAddCircle)) := by
    -- Proof comment: collapse the `i`th iterate of a translation to translation by `i • r`.
    simpa using congrFun (add_right_iterate (r : UnitAddCircle) i) (((x : ℝ) : UnitAddCircle))
  have hmul :
      (((x : ℝ) : UnitAddCircle) + i • (r : UnitAddCircle)) =
        ((((x : ℝ) + i * r : ℝ) : UnitAddCircle)) := by
    have hmul' : ((((i : ℝ) * r : ℝ) : UnitAddCircle)) = i • (r : UnitAddCircle) := by
      simpa [nsmul_eq_mul, mul_comm] using
        (AddCircle.coe_zsmul (p := (1 : ℝ)) (n := (i : ℤ)) (x := r))
    -- Proof comment: rewrite the iterate amount `i • r` back to the corresponding real scalar.
    rw [← hmul']
    rfl
  -- Proof comment: after normalizing the iterate on the circle, the standard `equivIco` formula
  -- turns the chart coordinate into an `Int.fract`.
  rw [hiter, hmul]
  simpa using (AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (x := ((x : ℝ) + i * r)))

/-- The `i`th Boolean bit of the half-partition itinerary records
whether the chart fractional part of `x + i * r` lies in `[1/2, 1)`. -/
private theorem unitAddCircleHalfBlockCode_eq_chartFractCode
    (r : ℝ) (n : ℕ+) (x : Set.Ico (0 : ℝ) 1) (i : Fin n) :
    unitAddCircleHalfBlockCode r n (((x : ℝ) : UnitAddCircle)) i = true ↔
      Int.fract ((x : ℝ) + (i : ℕ) * r) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  classical
  -- Proof comment: unfold the Boolean itinerary and rewrite right-half membership through the
  -- chart formula for the rotated point.
  simp [unitAddCircleHalfBlockCode]
  have hchart :
      (AddCircle.equivIco (1 : ℝ) 0
        ((((x : ℝ) : UnitAddCircle) + (i : ℕ) • (r : UnitAddCircle)) : UnitAddCircle) : ℝ) =
        Int.fract ((x : ℝ) + (i : ℕ) * r) := by
    -- Proof comment: this is the iterate chart formula rewritten after `simp` normalizes the
    -- iterate to translation by `i • r`.
    simpa using unitAddCircleRotation_iterate_eq_chartFract r (i : ℕ) x
  simpa [rightHalf, Set.mem_preimage] using
    congrArg (fun t : ℝ ↦ t ∈ Set.Ico (1 / 2 : ℝ) 1) hchart

/-- An injective relabeling gives an equivalence between the realized values of a map
and the realized values of its composition with the relabeling. -/
private noncomputable def rangeEquivCompOfInjective
    {α β γ : Type*} (f : α → β) (g : β → γ) (hg : Function.Injective g) :
    Set.range f ≃ Set.range (g ∘ f) :=
  (Equiv.Set.image g (Set.range f) hg).trans (Set.equivOfEq (Set.range_comp g f).symm)

/-- The explicit Boolean itinerary is the coordinatewise relabeling of
the transparent block code of the canonical half partition. -/
private theorem unitAddCircleHalfBlockCode_eq_labelPrefixBlockCode (r : ℝ) (n : ℕ+) :
    (unitAddCircleHalfBlockCode r n : UnitAddCircle → Fin n → Bool) =
      fun x ↦
        halfPartitionWordLabel n
          (blockCode ((· + (r : UnitAddCircle)))
            (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
            halfPartition n x) := by
  classical
  funext x i
  let y : UnitAddCircle := (((· + (r : UnitAddCircle)))^[i]) x
  change (if y ∈ rightHalf then true else false) =
    halfPartitionAtomToBool (halfPartition.toSimpleFunc y)
  exact Bool.eq_iff_iff.mpr (by
    rw [halfPartitionAtomToBool_toSimpleFunc_eq_true_iff]
    by_cases hy : y ∈ rightHalf <;> simp [hy])

/-- The canonical block partition of the half-circle partition has exactly the same distinct
length-`n` words as the textbook binary coding. -/
private theorem unitAddCircleHalfPartition_block_proj (r : ℝ) (n : ℕ+) :
    Nat.card ↥((halfPartition.block
      ((· + (r : UnitAddCircle)))
      (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).parts) =
      Nat.card ↥(Set.range (unitAddCircleHalfBlockCode r n)) := by
  -- Proof comment: first identify the owner block partition with the transparent prefix code, then
  -- use injective Boolean relabeling to transport the cardinality to the textbook itinerary.
  calc
    Nat.card ↥((halfPartition.block
        ((· + (r : UnitAddCircle)))
        (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).parts) =
        Nat.card ↥(Set.range
          (blockCode ((· + (r : UnitAddCircle)))
            (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
            halfPartition n)) := by
          simpa [block_eq_ofSimpleFunc_blockCode
            (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
            halfPartition n] using
            (Nat.card_congr
              (ofSimpleFuncRangeEquivParts
                (blockCode ((· + (r : UnitAddCircle)))
                  (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
                  halfPartition n)).symm)
    _ = Nat.card ↥(Set.range
          (fun x ↦
            halfPartitionWordLabel n
              (blockCode ((· + (r : UnitAddCircle)))
                (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
                halfPartition n x))) := by
            exact Nat.card_congr <|
              rangeEquivCompOfInjective
                (blockCode ((· + (r : UnitAddCircle)))
                  (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
                  halfPartition n)
                (halfPartitionWordLabel n)
                (halfPartitionWordLabel_injective n)
    _ = Nat.card ↥(Set.range (unitAddCircleHalfBlockCode r n)) := by
          rw [unitAddCircleHalfBlockCode_eq_labelPrefixBlockCode]

/-- If `r` is rational, then the rotation `x ↦ x + r` on
`AddCircle 1` is
periodic. -/
private theorem unitAddCircleRotation_iterate_eq_id_of_rational (r : ℝ)
    (hr : ∃ q : ℚ, (q : ℝ) = r) :
    ∃ n : ℕ, 0 < n ∧ (((· + (r : UnitAddCircle)))^[n] = id) := by
  rcases hr with ⟨q, rfl⟩
  refine ⟨q.den, q.pos, ?_⟩
  have horder : addOrderOf (((q : ℝ) : UnitAddCircle)) = q.den := by
    simpa using (AddCircle.addOrderOf_coe_rat (p := (1 : ℝ)) (q := q))
  have hzero : q.den • (((q : ℝ) : UnitAddCircle)) = 0 := by
    simpa [horder] using addOrderOf_nsmul_eq_zero (((q : ℝ) : UnitAddCircle))
  -- Proof comment: the `q.den`th iterate is translation by `q.den • q`, which is zero on the
  -- additive circle.
  ext x
  simpa [hzero] using congrFun (add_right_iterate (((q : ℝ) : UnitAddCircle)) q.den) x

/-- If `r` is rational, then every finite measurable partition has
dynamical
entropy `0` for the rotation `x ↦ x + r` on `AddCircle 1`. -/
theorem dynamicalEntropy_add_right_eq_zero_of_rational
    (r : ℝ) (hr : ∃ q : ℚ, (q : ℝ) = r) (part : MeasurableFinpartition UnitAddCircle) :
    h(volume, ((· + (r : UnitAddCircle))),
      (measurePreserving_add_right volume (r : UnitAddCircle)).measurable; part) = 0 := by
  obtain ⟨n, hn, hIter⟩ := unitAddCircleRotation_iterate_eq_id_of_rational r hr
  -- Proof comment: a rational rotation has a positive iterate equal to the identity, so the
  -- general periodic-iterate entropy lemma applies directly.
  exact dynamicalEntropy_eq_zero_of_iterate_eq_id (P := volume)
    ((· + (r : UnitAddCircle)))
    (measurePreserving_add_right volume (r : UnitAddCircle)).measurable part hn hIter

/-- If `r` is rational, then the Kolmogorov--Sinai entropy of the
rotation
`x ↦ x + r` on `AddCircle 1` is `0`. -/
theorem kolmogorovSinai_add_right_eq_zero_of_rational
    (r : ℝ) (hr : ∃ q : ℚ, (q : ℝ) = r) :
    h(volume, ((· + (r : UnitAddCircle))),
      (measurePreserving_add_right volume (r : UnitAddCircle)).measurable) = 0 := by
  rw [kolmogorov_sinai_entropy_def]
  refine le_antisymm ?_ ?_
  · -- Proof comment: every finite measurable partition has zero dynamical entropy under a
    -- rational rotation.
    refine sSup_le ?_
    rintro _ ⟨part, rfl⟩
    simpa using (dynamicalEntropy_add_right_eq_zero_of_rational r hr part).le
  · let trivialPart : MeasurableFinpartition UnitAddCircle :=
        MeasurableFinpartition.ofSimpleFunc (SimpleFunc.const UnitAddCircle ())
    have htrivial :
        h(volume, ((· + (r : UnitAddCircle))),
          (measurePreserving_add_right volume (r : UnitAddCircle)).measurable; trivialPart) = 0 :=
      dynamicalEntropy_add_right_eq_zero_of_rational r hr trivialPart
    -- Proof comment: the trivial one-atom partition contributes the explicit value `0` to the
    -- defining supremum.
    simpa using
      (le_sSup (Set.mem_range.mpr ⟨trivialPart, htrivial⟩) :
        0 ≤ sSup
          (Set.range fun part : MeasurableFinpartition UnitAddCircle ↦
            h(volume, ((· + (r : UnitAddCircle))),
              (measurePreserving_add_right volume (r : UnitAddCircle)).measurable; part)))

/-- The forward orbit of an irrational rotation parameter is dense on
`AddCircle 1`. -/
private theorem unitAddCircleDenseRange_nsmul_of_irrational
    (r : ℝ) (hr : Irrational r) :
    DenseRange (fun n : ℕ ↦ n • (r : UnitAddCircle)) := by
  have hz : DenseRange (fun z : ℤ ↦ z • (r : UnitAddCircle)) := by
    exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hr)
  exact denseRange_zsmul_iff_nsmul.mp hz

/-- Translating and negating the dense irrational orbit keeps it dense,
so the orbit of the half-partition endpoint `1 / 2` under backward iterates is dense as well. -/
private theorem unitAddCircleHalfEndpointDenseRange_of_irrational
    (r : ℝ) (hr : Irrational r) :
    DenseRange
      (fun n : ℕ ↦ ((1 / 2 : ℝ) : UnitAddCircle) - n • (r : UnitAddCircle)) := by
  let shiftNeg : UnitAddCircle → UnitAddCircle :=
    fun x ↦ ((1 / 2 : ℝ) : UnitAddCircle) - x
  have hshiftNeg_cont : Continuous shiftNeg := by
    dsimp [shiftNeg]
    exact (continuous_const : Continuous fun _ : UnitAddCircle ↦
      ((1 / 2 : ℝ) : UnitAddCircle)).sub
      (continuous_id : Continuous fun x : UnitAddCircle ↦ x)
  have hshiftNeg :
      Function.Surjective shiftNeg := by
    intro x
    refine ⟨((1 / 2 : ℝ) : UnitAddCircle) - x, ?_⟩
    simp [shiftNeg, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  -- Proof comment: compose the dense forward orbit with the circle automorphism `x ↦ 1/2 - x`.
  exact DenseRange.comp
    (Function.Surjective.denseRange hshiftNeg)
    (unitAddCircleDenseRange_nsmul_of_irrational r hr)
    hshiftNeg_cont

/-- The left-threshold chart values `Int.fract (- n * r)` form a dense
subset of `[0, 1)`. -/
private theorem unitAddCircleLeftThresholdDense_of_irrational
    (r : ℝ) (hr : Irrational r) :
    Dense
      (Set.range fun n : ℕ ↦
        (⟨Int.fract (-((n : ℕ) * r)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩ :
          Set.Ico (0 : ℝ) 1)) := by
  let leftThreshold : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
    ⟨Int.fract (-((n : ℕ) * r)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  have hdNeg :
      DenseRange (fun n : ℕ ↦ -(n • (r : UnitAddCircle))) := by
    let negMap : UnitAddCircle → UnitAddCircle := fun z ↦ -z
    have hneg_surj : Function.Surjective negMap := by
      intro z
      refine ⟨-z, ?_⟩
      simp [negMap]
    -- Proof comment: negation is a continuous circle automorphism, so it preserves density of the
    -- forward irrational orbit.
    exact DenseRange.comp
      (Function.Surjective.denseRange hneg_surj)
      (unitAddCircleDenseRange_nsmul_of_irrational r hr)
      continuous_neg
  rw [dense_iff_exists_between]
  intro a b hab
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (a : ℝ) b
  have hU_open : IsOpen U := by
    -- Proof comment: away from the seam at `0`, the quotient map `ℝ → AddCircle 1` is an open
    -- partial homeomorphism, so open real subintervals stay open on the circle.
    simpa [U] using
      (AddCircle.openPartialHomeomorphCoe (p := (1 : ℝ)) (a := (0 : ℝ))).isOpen_image_of_subset_source
        isOpen_Ioo (by
          intro x hx
          constructor
          · linarith [a.2.1, hx.1]
          · linarith [b.2.2, hx.2])
  have hU_nonempty : U.Nonempty := by
    rcases Set.nonempty_Ioo.mpr hab with ⟨x, hx⟩
    exact ⟨((x : ℝ) : UnitAddCircle), ⟨x, hx, rfl⟩⟩
  rcases (hdNeg : Dense (Set.range fun n : ℕ ↦ -(n • (r : UnitAddCircle)))).inter_open_nonempty
      U hU_open hU_nonempty with ⟨z, hzU, hzRange⟩
  rcases hzRange with ⟨n, rfl⟩
  rcases hzU with ⟨x, hx, hxEq⟩
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := by
    constructor
    · linarith [a.2.1, hx.1]
    · linarith [b.2.2, hx.2]
  have hxChart :
      (AddCircle.equivIco (1 : ℝ) 0 (((x : ℝ) : UnitAddCircle)) : ℝ) = x := by
    rw [AddCircle.coe_equivIco_mk_apply]
    simpa [Int.fract_eq_self.mpr hxIco]
  have hnChart :
      (AddCircle.equivIco (1 : ℝ) 0 (-(n • (r : UnitAddCircle))) : ℝ) =
        Int.fract (-((n : ℕ) * r)) := by
    have hnsmul_eq :
        -(n • (r : UnitAddCircle)) = (-((r * (n : ℝ)) : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_nsmul]
      congr 1
      rw [nsmul_eq_mul]
      ring
    rw [hnsmul_eq]
    simpa [mul_comm] using
      (AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (x := -(r * (n : ℝ))))
  have hthreshold :
      Int.fract (-((n : ℕ) * r)) ∈ Set.Ioo (a : ℝ) b := by
    -- Proof comment: the dense circle hit in the seam-free interval lifts back to the concrete
    -- chart point `Int.fract (- n * r)`.
    have hEq : x = Int.fract (-((n : ℕ) * r)) := by
      simpa [hxChart, hnChart] using
        congrArg (fun z : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) hxEq
    exact hEq ▸ hx
  refine ⟨leftThreshold n, ⟨n, rfl⟩, hthreshold.1, hthreshold.2⟩

/-- For `x, t ∈ [0, 1)`, the fractional part of `x + t` lies in the
right half of the unit interval exactly when `x + t` lands in the first or second translated copy
of `[1 / 2, 1)`. -/
private theorem fract_add_mem_rightHalf_iff
    {x t : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    Int.fract (x + t) ∈ Set.Ico (1 / 2 : ℝ) 1 ↔
      x + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 := by
  rw [Set.mem_union]
  by_cases hwrap : x + t < 1
  · have hfract : Int.fract (x + t) = x + t := by
      exact Int.fract_eq_self.mpr ⟨by linarith [hx.1, ht.1], hwrap⟩
    rw [hfract]
    constructor
    · intro hmem
      exact Or.inl hmem
    · intro hmem
      rcases hmem with hmem | hmem
      · exact hmem
      · exfalso
        linarith [hmem.1, hwrap]
  · have hge1 : 1 ≤ x + t := by
      linarith
    have hlt2 : x + t < 2 := by
      linarith [hx.2, ht.2]
    have hfract : Int.fract (x + t) = x + t - 1 := by
      have hmem : x + t - 1 ∈ Set.Ico (0 : ℝ) 1 := by
        constructor <;> linarith
      calc
        Int.fract (x + t) = Int.fract ((x + t - 1) + (1 : ℤ)) := by
          congr 1
          ring
        _ = Int.fract (x + t - 1) := by
          simp
        _ = x + t - 1 := Int.fract_eq_self.mpr hmem
    rw [hfract]
    constructor
    · intro hmem
      exact Or.inr <| by
        constructor <;> linarith [hmem.1, hmem.2]
    · intro hmem
      rcases hmem with hmem | hmem
      · exfalso
        linarith [hmem.2, hge1]
      · constructor <;> linarith [hmem.1, hmem.2]

/-- The `i`th right-half itinerary bit is controlled by the translated
chart coordinate `Int.fract (i * r)`, so only one wraparound can occur on `[0, 1)`. -/
private theorem chartRightHalfIterate_mem_iff
    (r : ℝ) (i : ℕ) (x : Set.Ico (0 : ℝ) 1) :
    Int.fract ((x : ℝ) + i * r) ∈ Set.Ico (1 / 2 : ℝ) 1 ↔
      (x : ℝ) + Int.fract (i * r) ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 := by
  rcases (Int.fract_eq_iff).mp (rfl : Int.fract (i * r) = Int.fract (i * r)) with
    ⟨ht0, ht1, ⟨z, hz⟩⟩
  have hfract :
      Int.fract ((x : ℝ) + i * r) = Int.fract ((x : ℝ) + Int.fract (i * r)) := by
    -- Proof comment: discard the integer part of `i * r`, since `Int.fract` is invariant under
    -- integer translations.
    calc
      Int.fract ((x : ℝ) + i * r) = Int.fract (((x : ℝ) + Int.fract (i * r)) + z) := by
        congr 1
        linarith
      _ = Int.fract ((x : ℝ) + Int.fract (i * r)) := by
        simpa [add_assoc] using Int.fract_add_intCast ((x : ℝ) + Int.fract (i * r)) z
  rw [hfract]
  exact fract_add_mem_rightHalf_iff x.2 ⟨ht0, ht1⟩

/-- The finite chart thresholds where one of the first `n` itinerary
coordinates can change. -/
private noncomputable def unitAddCircleHalfCutPoints (r : ℝ) (n : ℕ+) : Finset ℝ :=
  (Finset.univ.image fun i : Fin n ↦ Int.fract (-((i : ℕ) * r))) ∪
    (Finset.univ.image fun i : Fin n ↦ Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r))

/-- The initial chart point `0` is always one of the half-itinerary
cut points, coming from the zeroth iterate. -/
private theorem zero_mem_unitAddCircleHalfCutPoints (r : ℝ) (n : ℕ+) :
    (0 : ℝ) ∈ unitAddCircleHalfCutPoints r n := by
  refine Finset.mem_union.mpr (Or.inl ?_)
  refine Finset.mem_image.mpr ?_
  refine ⟨0, by simp, ?_⟩
  simp

/-- Each translated lower half-endpoint contributes one of the cut
points governing the length-`n` Boolean code. -/
private theorem leftThreshold_mem_unitAddCircleHalfCutPoints (r : ℝ) (n : ℕ+) (i : Fin n) :
    Int.fract (-((i : ℕ) * r)) ∈ unitAddCircleHalfCutPoints r n := by
  refine Finset.mem_union.mpr (Or.inl ?_)
  exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩

/-- Each translated upper half-endpoint contributes one of the cut
points governing the length-`n` Boolean code. -/
private theorem halfThreshold_mem_unitAddCircleHalfCutPoints (r : ℝ) (n : ℕ+) (i : Fin n) :
    Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r) ∈ unitAddCircleHalfCutPoints r n := by
  refine Finset.mem_union.mpr (Or.inr ?_)
  exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩

/-- Every cut point produced by the first `n` itinerary coordinates lies
in the chart interval `[0, 1)`. -/
private theorem mem_Ico_of_mem_unitAddCircleHalfCutPoints
    (r : ℝ) (n : ℕ+) {c : ℝ} (hc : c ∈ unitAddCircleHalfCutPoints r n) :
    c ∈ Set.Ico (0 : ℝ) 1 := by
  rcases Finset.mem_union.mp hc with hc | hc
  · rcases Finset.mem_image.mp hc with ⟨i, -, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rcases Finset.mem_image.mp hc with ⟨i, -, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Once no endpoint of `Set.Ico a b` occurs inside `(x, y]`, the
indicator of that interval is constant between `x` and `y`. -/
private theorem mem_Ico_iff_mem_Ico_of_noEndpointsBetween
    {a b x y : ℝ} (hxy : x ≤ y) (ha : a ∉ Set.Ioc x y) (hb : b ∉ Set.Ioc x y) :
    x ∈ Set.Ico a b ↔ y ∈ Set.Ico a b := by
  constructor
  · intro hx
    constructor
    · have hax : a ≤ x := hx.1
      linarith
    · by_contra hylt
      exact hb ⟨hx.2, le_of_not_gt hylt⟩
  · intro hy
    constructor
    · by_contra hax
      exact ha ⟨lt_of_not_ge hax, hy.1⟩
    · linarith [hy.2, hxy]

/-- On `[0, 1)`, the two edge intervals
`Set.Ico 0 a ∪ Set.Ico b 1` are the complement of the middle interval `Set.Ico a b`. -/
private theorem mem_edgeIntervals_iff_not_mem_middleIco
    {a b x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hab : a ≤ b) :
    x ∈ Set.Ico (0 : ℝ) a ∪ Set.Ico b 1 ↔ x ∉ Set.Ico a b := by
  constructor
  · intro hxedge
    intro hmid
    rcases hxedge with hxleft | hxright
    · linarith [hxleft.2, hmid.1]
    · linarith [hmid.2, hxright.1]
  · intro hxmid
    by_cases hxa : x < a
    · exact Or.inl ⟨hx.1, hxa⟩
    · have hax : a ≤ x := le_of_not_gt hxa
      have hxb : ¬ x < b := by
        intro hxb
        exact hxmid ⟨hax, hxb⟩
      exact Or.inr ⟨le_of_not_gt hxb, hx.2⟩

/-- On a chart interval containing no cut point, the Boolean itinerary
of length `n` is constant as long as the right endpoint is not itself a cut point. -/
private theorem unitAddCircleHalfCode_eq_of_noCutBetween
    (r : ℝ) (n : ℕ+) {x y : Set.Ico (0 : ℝ) 1}
    (hxy : (x : ℝ) ≤ y)
    (hycut : (y : ℝ) ∉ unitAddCircleHalfCutPoints r n)
    (hnoCut :
      ∀ {c : ℝ}, c ∈ unitAddCircleHalfCutPoints r n → c ∈ Set.Ioc (x : ℝ) y → False) :
    unitAddCircleHalfBlockCode r n (((x : ℝ) : UnitAddCircle)) =
      unitAddCircleHalfBlockCode r n (((y : ℝ) : UnitAddCircle)) := by
  -- Proof comment: each coordinate changes only when the chart variable crosses one of the two
  -- translated half-endpoints recorded in `unitAddCircleHalfCutPoints`.
  funext i
  rw [Bool.eq_iff_iff]
  let t : ℝ := Int.fract ((i : ℕ) * r)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hleft_not :
      Int.fract (-((i : ℕ) * r)) ∉ Set.Ioc (x : ℝ) y := by
    intro hmem
    exact hnoCut (leftThreshold_mem_unitAddCircleHalfCutPoints r n i) hmem
  have hhalf_not :
      Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r) ∉ Set.Ioc (x : ℝ) y := by
    intro hmem
    exact hnoCut (halfThreshold_mem_unitAddCircleHalfCutPoints r n i) hmem
  have hhalf_shift :
      Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r) = Int.fract ((1 / 2 : ℝ) - t) := by
    rcases (Int.fract_eq_iff).mp (show Int.fract ((i : ℕ) * r) = t by rfl) with
      ⟨-, -, ⟨z, hz⟩⟩
    calc
      Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r) = Int.fract (((1 / 2 : ℝ) - t) - z) := by
        congr 1
        linarith
      _ = Int.fract ((1 / 2 : ℝ) - t) := by
        simpa using Int.fract_sub_intCast ((1 / 2 : ℝ) - t) z
  -- Proof comment: compare the `i`th Boolean bit by rewriting it through the chart and then
  -- showing that `x` and `y` lie in the same cut-free component.
  calc
    unitAddCircleHalfBlockCode r n (((x : ℝ) : UnitAddCircle)) i = true ↔
        Int.fract ((x : ℝ) + (i : ℕ) * r) ∈ Set.Ico (1 / 2 : ℝ) 1 :=
      unitAddCircleHalfBlockCode_eq_chartFractCode r n x i
    _ ↔ (x : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 :=
      chartRightHalfIterate_mem_iff r (i : ℕ) x
    _ ↔ (y : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 := by
      by_cases ht0 : t = 0
      · have hx_union :
            (x : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 ↔
              (x : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
          constructor
          · intro hxmem
            rcases hxmem with hxmem | hxmem
            · simpa [t, ht0] using hxmem
            · exfalso
              linarith [x.2.2, hxmem.1]
          · intro hxmem
            exact Or.inl <| by simpa [t, ht0] using hxmem
        have hy_union :
            (y : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 ↔
              (y : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
          constructor
          · intro hymem
            rcases hymem with hymem | hymem
            · simpa [t, ht0] using hymem
            · exfalso
              linarith [y.2.2, hymem.1]
          · intro hymem
            exact Or.inl <| by simpa [t, ht0] using hymem
        have hhalf_eq :
            Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r) = (1 / 2 : ℝ) := by
          rw [hhalf_shift, ht0]
          norm_num
        have htop_not : (1 : ℝ) ∉ Set.Ioc (x : ℝ) y := by
          intro hmem
          linarith [y.2.2, hmem.2]
        have hmid :
            (x : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 ↔ (y : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
          refine mem_Ico_iff_mem_Ico_of_noEndpointsBetween hxy ?_ htop_not
          intro hmem
          exact hhalf_not <| by
            rw [Set.mem_Ioc, hhalf_eq]
            exact hmem
        exact hx_union.trans (hmid.trans hy_union.symm)
      · have ht_pos : 0 < t := by
          exact lt_of_le_of_ne ht.1 (by simpa [eq_comm] using ht0)
        have hleft_eq : Int.fract (-((i : ℕ) * r)) = 1 - t := by
          have hne : Int.fract ((i : ℕ) * r) ≠ 0 := by
            simpa [t] using ht0
          simpa [t] using (Int.fract_neg hne : Int.fract (-((i : ℕ) * r)) = 1 - Int.fract ((i : ℕ) * r))
        by_cases hhalf_le : t ≤ (1 / 2 : ℝ)
        · have hhalf_eq :
              Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r) = (1 / 2 : ℝ) - t := by
            rw [hhalf_shift]
            exact Int.fract_eq_self.mpr <| by
              constructor <;> linarith
          have hx_union :
              (x : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 ↔
                (x : ℝ) ∈ Set.Ico ((1 / 2 : ℝ) - t) (1 - t) := by
            constructor
            · intro hxmem
              rcases hxmem with hxmem | hxmem
              · have hxlo : (1 / 2 : ℝ) ≤ (x : ℝ) + t := hxmem.1
                have hxhi : (x : ℝ) + t < 1 := hxmem.2
                constructor <;> linarith
              · exfalso
                linarith [x.2.2, hhalf_le, hxmem.1]
            · intro hxmem
              have hxlo : (1 / 2 : ℝ) - t ≤ (x : ℝ) := hxmem.1
              have hxhi : (x : ℝ) < 1 - t := hxmem.2
              exact Or.inl <| by
                constructor <;> linarith
          have hy_union :
              (y : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 ↔
                (y : ℝ) ∈ Set.Ico ((1 / 2 : ℝ) - t) (1 - t) := by
            constructor
            · intro hymem
              rcases hymem with hymem | hymem
              · have hylo : (1 / 2 : ℝ) ≤ (y : ℝ) + t := hymem.1
                have hyhi : (y : ℝ) + t < 1 := hymem.2
                constructor <;> linarith
              · exfalso
                linarith [y.2.2, hhalf_le, hymem.1]
            · intro hymem
              have hylo : (1 / 2 : ℝ) - t ≤ (y : ℝ) := hymem.1
              have hyhi : (y : ℝ) < 1 - t := hymem.2
              exact Or.inl <| by
                constructor <;> linarith
          have hmid :
              (x : ℝ) ∈ Set.Ico ((1 / 2 : ℝ) - t) (1 - t) ↔
                (y : ℝ) ∈ Set.Ico ((1 / 2 : ℝ) - t) (1 - t) := by
            refine mem_Ico_iff_mem_Ico_of_noEndpointsBetween hxy ?_ ?_
            · intro hmem
              exact hhalf_not <| by
                rw [Set.mem_Ioc, hhalf_eq]
                constructor <;> linarith [hmem.1, hmem.2]
            · simpa [hleft_eq] using hleft_not
          exact hx_union.trans (hmid.trans hy_union.symm)
        · have hhalf_lt : (1 / 2 : ℝ) < t := lt_of_not_ge hhalf_le
          have hhalf_eq :
              Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r) = (3 / 2 : ℝ) - t := by
            rw [hhalf_shift]
            have hfract_eq :
                Int.fract ((1 / 2 : ℝ) - t) = (3 / 2 : ℝ) - t := by
              calc
                Int.fract ((1 / 2 : ℝ) - t) = Int.fract (((3 / 2 : ℝ) - t) - (1 : ℤ)) := by
                  ring
                _ = Int.fract ((3 / 2 : ℝ) - t) := by
                  simpa using Int.fract_sub_intCast ((3 / 2 : ℝ) - t) (1 : ℤ)
                _ = (3 / 2 : ℝ) - t := by
                  have ht_lt_one : t < 1 := ht.2
                  refine Int.fract_eq_self.mpr ?_
                  constructor
                  · linarith
                  · linarith
            exact hfract_eq
          have hx_edge :
              (x : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 ↔
                (x : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico ((3 / 2 : ℝ) - t) 1 := by
            constructor
            · intro hxmem
              rcases hxmem with hxmem | hxmem
              · exact Or.inl <| by
                  have hxhi : (x : ℝ) + t < 1 := hxmem.2
                  constructor
                  · exact x.2.1
                  · linarith
              · exact Or.inr <| by
                  have hxlo : (3 / 2 : ℝ) ≤ (x : ℝ) + t := hxmem.1
                  have hxhi : (x : ℝ) + t < 2 := hxmem.2
                  constructor
                  · linarith
                  · exact x.2.2
            · intro hxmem
              rcases hxmem with hxmem | hxmem
              · exact Or.inl <| by
                  have hxlo : (x : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) := hxmem
                  constructor
                  · linarith [hhalf_lt, hxlo.1]
                  · linarith [hxlo.2]
              · exact Or.inr <| by
                  have hxhi : (x : ℝ) ∈ Set.Ico ((3 / 2 : ℝ) - t) 1 := hxmem
                  constructor <;> linarith [hxhi.1, hxhi.2, ht.2]
          have hy_edge :
              (y : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 ↔
                (y : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico ((3 / 2 : ℝ) - t) 1 := by
            constructor
            · intro hymem
              rcases hymem with hymem | hymem
              · exact Or.inl <| by
                  have hyhi : (y : ℝ) + t < 1 := hymem.2
                  constructor
                  · exact y.2.1
                  · linarith
              · exact Or.inr <| by
                  have hylo : (3 / 2 : ℝ) ≤ (y : ℝ) + t := hymem.1
                  have hyhi : (y : ℝ) + t < 2 := hymem.2
                  constructor
                  · linarith
                  · exact y.2.2
            · intro hymem
              rcases hymem with hymem | hymem
              · exact Or.inl <| by
                  have hylo : (y : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) := hymem
                  constructor
                  · linarith [hhalf_lt, hylo.1]
                  · linarith [hylo.2]
              · exact Or.inr <| by
                  have hyhi : (y : ℝ) ∈ Set.Ico ((3 / 2 : ℝ) - t) 1 := hymem
                  constructor <;> linarith [hyhi.1, hyhi.2, ht.2]
          have hmid :
              (x : ℝ) ∈ Set.Ico (1 - t) ((3 / 2 : ℝ) - t) ↔
                (y : ℝ) ∈ Set.Ico (1 - t) ((3 / 2 : ℝ) - t) := by
            refine mem_Ico_iff_mem_Ico_of_noEndpointsBetween hxy ?_ ?_
            · simpa [hleft_eq] using hleft_not
            · intro hmem
              exact hhalf_not <| by
                rw [Set.mem_Ioc, hhalf_eq]
                constructor <;> linarith [hmem.1, hmem.2]
          have hedge :
              (x : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico ((3 / 2 : ℝ) - t) 1 ↔
                (y : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico ((3 / 2 : ℝ) - t) 1 := by
            calc
              (x : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico ((3 / 2 : ℝ) - t) 1 ↔
                  (x : ℝ) ∉ Set.Ico (1 - t) ((3 / 2 : ℝ) - t) := by
                    exact mem_edgeIntervals_iff_not_mem_middleIco x.2 (by linarith)
              _ ↔ (y : ℝ) ∉ Set.Ico (1 - t) ((3 / 2 : ℝ) - t) := by
                    exact not_congr hmid
              _ ↔ (y : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico ((3 / 2 : ℝ) - t) 1 := by
                    exact (mem_edgeIntervals_iff_not_mem_middleIco y.2 (by linarith)).symm
          exact hx_edge.trans (hedge.trans hy_edge.symm)
    _ ↔ Int.fract ((y : ℝ) + (i : ℕ) * r) ∈ Set.Ico (1 / 2 : ℝ) 1 :=
      (chartRightHalfIterate_mem_iff r (i : ℕ) y).symm
    _ ↔ unitAddCircleHalfBlockCode r n (((y : ℝ) : UnitAddCircle)) i = true :=
      (unitAddCircleHalfBlockCode_eq_chartFractCode r n y i).symm

/-- The cut family controlling the first `n` coordinates has at most
`2 n` distinct chart points. -/
private theorem card_unitAddCircleHalfCutPoints_le_two_mul (r : ℝ) (n : ℕ+) :
    (unitAddCircleHalfCutPoints r n).card ≤ 2 * (n : ℕ) := by
  classical
  dsimp [unitAddCircleHalfCutPoints]
  calc
    ((Finset.univ.image fun i : Fin n ↦ Int.fract (-((i : ℕ) * r))) ∪
        Finset.univ.image fun i : Fin n ↦ Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r)).card ≤
        (Finset.univ.image fun i : Fin n ↦ Int.fract (-((i : ℕ) * r))).card +
          (Finset.univ.image fun i : Fin n ↦ Int.fract ((1 / 2 : ℝ) - (i : ℕ) * r)).card := by
      exact Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card := by
      exact add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (n : ℕ) := by
      simp [two_mul]

/-- A length-n block of the half partition under any rotation has at most 2n atoms. -/
theorem card_halfPartition_block_le_two_mul
    (r : ℝ) (n : ℕ+) :
    Nat.card ↥((halfPartition.block
      ((· + (r : UnitAddCircle)))
      (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).parts) ≤
      2 * (n : ℕ) := by
  rw [unitAddCircleHalfPartition_block_proj]
  -- Proof comment: the explicit Boolean code is controlled by the finite family of translated
  -- chart endpoints isolated by `chartRightHalfIterate_mem_iff`.
  let cuts := unitAddCircleHalfCutPoints r n
  have hcuts_zero : (0 : ℝ) ∈ cuts := zero_mem_unitAddCircleHalfCutPoints r n
  have hcuts_card : cuts.card ≤ 2 * (n : ℕ) := card_unitAddCircleHalfCutPoints_le_two_mul r n
  let Φ : ↥cuts → ↥(Set.range (unitAddCircleHalfBlockCode r n)) := fun c ↦
    ⟨unitAddCircleHalfBlockCode r n (((c : ℝ) : UnitAddCircle)),
      ⟨(((c : ℝ) : UnitAddCircle)), rfl⟩⟩
  have hsurj : Function.Surjective Φ := by
    intro w
    rcases w.2 with ⟨z, hz⟩
    have hx_chart :
        ((AddCircle.equivIco (1 : ℝ) 0 z : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) ∈
          Set.Ico (0 : ℝ) 1 := by
      simpa using
        ((AddCircle.equivIco (1 : ℝ) 0 z : Set.Ico (0 : ℝ) ((0 : ℝ) + 1))).2
    let x : Set.Ico (0 : ℝ) 1 :=
      ⟨((AddCircle.equivIco (1 : ℝ) 0 z : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ), hx_chart⟩
    have hxz_raw :
        ((((AddCircle.equivIco (1 : ℝ) 0 z : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) :
          UnitAddCircle)) = z := by
      change
        (AddCircle.equivIco (1 : ℝ) 0).symm (AddCircle.equivIco (1 : ℝ) 0 z) = z
      exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
    have hxz : (((x : ℝ) : UnitAddCircle)) = z := by
      simpa [x] using hxz_raw
    by_cases hxcut : (x : ℝ) ∈ cuts
    · -- Proof comment: if the chart point is already a cut point, it is its own representative.
      refine ⟨⟨(x : ℝ), hxcut⟩, ?_⟩
      apply Subtype.ext
      simpa [Φ] using (congrArg (unitAddCircleHalfBlockCode r n) hxz).trans hz
    · -- Proof comment: otherwise choose the maximal cut point below `x`; no cut lies in the
      -- open interval from that representative to `x`, so the Boolean code stays constant there.
      let below : Finset ℝ := cuts.filter fun c ↦ c ≤ (x : ℝ)
      have hbelow_nonempty : below.Nonempty := by
        refine ⟨0, ?_⟩
        simp [below, hcuts_zero, x.2.1]
      let c : ℝ := below.max' hbelow_nonempty
      have hc_mem_below : c ∈ below := Finset.max'_mem below hbelow_nonempty
      have hc_mem : c ∈ cuts := (Finset.mem_filter.mp hc_mem_below).1
      have hc_le : c ≤ (x : ℝ) := (Finset.mem_filter.mp hc_mem_below).2
      have hc_ico : c ∈ Set.Ico (0 : ℝ) 1 := mem_Ico_of_mem_unitAddCircleHalfCutPoints r n hc_mem
      let xc : Set.Ico (0 : ℝ) 1 := ⟨c, hc_ico⟩
      have hnoCut :
          ∀ {d : ℝ}, d ∈ cuts → d ∈ Set.Ioc (xc : ℝ) (x : ℝ) → False := by
        intro d hd hdIoc
        have hd_mem_below : d ∈ below := Finset.mem_filter.mpr ⟨hd, hdIoc.2⟩
        have hd_le_c : d ≤ c := Finset.le_max' below d hd_mem_below
        exact hdIoc.1.not_ge hd_le_c
      have hcode :
          unitAddCircleHalfBlockCode r n (((xc : ℝ) : UnitAddCircle)) =
            unitAddCircleHalfBlockCode r n (((x : ℝ) : UnitAddCircle)) :=
        unitAddCircleHalfCode_eq_of_noCutBetween r n hc_le hxcut hnoCut
      refine ⟨⟨c, hc_mem⟩, ?_⟩
      apply Subtype.ext
      simpa [Φ] using hcode.trans ((congrArg (unitAddCircleHalfBlockCode r n) hxz).trans hz)
  calc
    Nat.card ↥(Set.range (unitAddCircleHalfBlockCode r n)) ≤ Nat.card ↥cuts := by
      exact Nat.card_le_card_of_surjective Φ hsurj
    _ = cuts.card := by
      simp
    _ ≤ 2 * (n : ℕ) := hcuts_card

/-- The candidate generating family consists of all backward
iterate-preimages of the two half-circle atoms. -/
private def unitAddCircleHalfGeneratorFamily (r : ℝ) : Set (Set UnitAddCircle) :=
  ⋃ n : ℕ,
    Set.range fun A : halfPartition.parts ↦
      (((· + (r : UnitAddCircle)))^[n]) ⁻¹'
        ((A.1 : Subtype (MeasurableSet : Set UnitAddCircle → Prop)) : Set UnitAddCircle)

/-- The full Boolean half-circle itinerary records, for each iterate,
whether the orbit point lies in the right half-circle. -/
private noncomputable def unitAddCircleHalfItinerary (r : ℝ) :
    UnitAddCircle → ℕ → Bool := by
  classical
  exact fun z n ↦ if ((((· + (r : UnitAddCircle)))^[n]) z ∈ rightHalf) then true else false

/-- The full Boolean half-circle itinerary is measurable for the
σ-algebra generated by the backward iterates of the half partition. -/
private theorem measurable_unitAddCircleHalfItinerary_generateFrom
    (r : ℝ) :
    Measurable[MeasurableSpace.generateFrom (unitAddCircleHalfGeneratorFamily r), inferInstance]
      (unitAddCircleHalfItinerary r) := by
  let G := unitAddCircleHalfGeneratorFamily r
  -- Proof comment: each coordinate is the indicator of one generator set, so product
  -- measurability follows from coordinatewise measurability.
  change Measurable[MeasurableSpace.generateFrom G, inferInstance] (unitAddCircleHalfItinerary r)
  refine @Measurable.of_eval _ _ (fun _ : ℕ ↦ Bool) (MeasurableSpace.generateFrom G)
    _ (unitAddCircleHalfItinerary r) ?_
  intro n
  let s : Set UnitAddCircle :=
    (((· + (r : UnitAddCircle)))^[n]) ⁻¹' rightHalf
  have hs_mem : s ∈ G := by
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    refine Set.mem_range.mpr ?_
    refine ⟨⟨unitAddCircleRightHalfSet, unitAddCircleRightHalf_mem_parts⟩, ?_⟩
    ext z
    rfl
  have hs : MeasurableSet[MeasurableSpace.generateFrom G] s := by
    exact MeasurableSpace.measurableSet_generateFrom hs_mem
  classical
  exact (measurable_const.piecewise hs measurable_const :
      Measurable[MeasurableSpace.generateFrom G, inferInstance] (s.piecewise (fun _ : UnitAddCircle ↦ true) fun _ ↦ false))

/-- The standard `[0,1)` chart on `AddCircle 1`. -/
private theorem addCircleEquivIco_mem_Ico_one (z : UnitAddCircle) :
    ((AddCircle.equivIco (1 : ℝ) 0 z : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) ∈
      Set.Ico (0 : ℝ) 1 := by
  simpa using (AddCircle.equivIco (1 : ℝ) 0 z).2

/-- The standard `[0,1)` chart on `AddCircle 1`, recast to the codomain
`Set.Ico (0 : ℝ) 1`. -/
private abbrev unitAddCircleChart : UnitAddCircle → Set.Ico (0 : ℝ) 1 :=
  fun z ↦ ⟨(AddCircle.equivIco (1 : ℝ) 0 z : ℝ), addCircleEquivIco_mem_Ico_one z⟩

/-- The unit-circle chart with the original upper endpoint `0 + 1`. -/
private abbrev unitAddCircleChartOld (z : UnitAddCircle) : Set.Ico (0 : ℝ) ((0 : ℝ) + 1) :=
  AddCircle.equivIco (1 : ℝ) 0 z

/-- Passing to the normalized `[0,1)` chart and back to the circle
recovers the original point. -/
private theorem unitAddCircleChart_roundtrip (z : UnitAddCircle) :
    (((unitAddCircleChart z : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle) = z := by
  have hraw : ((unitAddCircleChartOld z : ℝ) : UnitAddCircle) = z := by
    change (AddCircle.equivIco (1 : ℝ) 0).symm (AddCircle.equivIco (1 : ℝ) 0 z) = z
    exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
  simpa [unitAddCircleChart, unitAddCircleChartOld] using hraw

/-- Each dense left-threshold chart ray is a Boolean combination of the
time-`0` and time-`n` half-partition generators. -/
private theorem chartPreimageIioLeftThreshold_eq_generatorPieces
    (r : ℝ) (n : ℕ) :
    (fun z : UnitAddCircle ↦ (unitAddCircleChart z : ℝ)) ⁻¹'
        Set.Iio (Int.fract (-((n : ℕ) * r))) =
      if Int.fract (-((n : ℕ) * r)) ≤ (1 / 2 : ℝ) then
        rightHalfᶜ ∩
          (((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) ⁻¹' rightHalf)
      else
        rightHalfᶜ ∪
          (rightHalf ∩
            (((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) ⁻¹' rightHalf)) := by
  let t : ℝ := Int.fract ((n : ℕ) * r)
  let a : ℝ := Int.fract (-((n : ℕ) * r))
  ext z
  let x : Set.Ico (0 : ℝ) 1 := unitAddCircleChart z
  change (x : ℝ) < a ↔
    z ∈
      if a ≤ (1 / 2 : ℝ) then
        rightHalfᶜ ∩
          (((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) ⁻¹' rightHalf)
      else
        rightHalfᶜ ∪
          (rightHalf ∩
            (((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) ⁻¹' rightHalf))
  have hxz : (((x : ℝ) : UnitAddCircle)) = z := by
    have hraw :
        (((((AddCircle.equivIco (1 : ℝ) 0) z : Set.Ico (0 : ℝ) ((0 : ℝ) + 1)) : ℝ) :
          UnitAddCircle)) = z := by
      change (AddCircle.equivIco (1 : ℝ) 0).symm (AddCircle.equivIco (1 : ℝ) 0 z) = z
      exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z
    simpa [x, unitAddCircleChart] using hraw
  have hz_right :
      z ∈ rightHalf ↔ (x : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    -- Proof comment: rewrite right-half membership through the normalized `[0,1)` chart.
    simpa [hxz] using (coe_mem_rightHalf_iff (t := (x : ℝ)) x.2)
  have hz_notRight :
      z ∈ rightHalfᶜ ↔ (x : ℝ) < (1 / 2 : ℝ) := by
    rw [Set.mem_compl_iff]
    constructor
    · intro hz
      by_contra hxhalf
      exact hz <| hz_right.mpr ⟨le_of_not_gt hxhalf, x.2.2⟩
    · intro hxhalf hz
      exact not_lt_of_ge (hz_right.mp hz).1 hxhalf
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hz_iter :
      ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) z) ∈ rightHalf) ↔
        (x : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 := by
    have hfract :
        ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) z) ∈
            rightHalf) ↔
          Int.fract ((x : ℝ) + (n : ℕ) * r) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
      have hfract' :
          ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) (((x : ℝ) : UnitAddCircle))) ∈
              rightHalf) ↔
            Int.fract ((x : ℝ) + (n : ℕ) * r) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
        have hchart :
            (AddCircle.equivIco (1 : ℝ) 0
              ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n])
                (((x : ℝ) : UnitAddCircle))) : UnitAddCircle) : ℝ) =
              Int.fract ((x : ℝ) + (n : ℕ) * r) :=
          unitAddCircleRotation_iterate_eq_chartFract r n x
        simpa [rightHalf, Set.mem_preimage] using
          congrArg (fun s : ℝ ↦ s ∈ Set.Ico (1 / 2 : ℝ) 1) hchart
      simpa [hxz] using hfract'
    exact hfract.trans <| by simpa [t] using (chartRightHalfIterate_mem_iff r n x)
  have hz_iter_le (htle : t ≤ (1 / 2 : ℝ)) :
      ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) z) ∈
          rightHalf) ↔
        (x : ℝ) ∈ Set.Ico ((1 / 2 : ℝ) - t) (1 - t) := by
    -- Proof comment: when the translated threshold stays in the first half, the iterate-right
    -- condition is a single interval in the chart.
    calc
      ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) z) ∈ rightHalf) ↔
          (x : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 :=
        hz_iter
      _ ↔ (x : ℝ) ∈ Set.Ico ((1 / 2 : ℝ) - t) (1 - t) := by
        constructor
        · intro hmem
          rcases hmem with hmem | hmem
          · constructor
            · linarith [hmem.1]
            · linarith [hmem.2]
          · exfalso
            have hxplus_lt : (x : ℝ) + t < (3 / 2 : ℝ) := by
              linarith [x.2.2, htle]
            exact not_lt_of_ge hmem.1 hxplus_lt
        · intro hmem
          exact Or.inl <| by
            constructor
            · linarith [hmem.1]
            · linarith [hmem.2]
  have hz_iter_ge (htge : (1 / 2 : ℝ) ≤ t) :
      ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) z) ∈
          rightHalf) ↔
        (x : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico ((3 / 2 : ℝ) - t) 1 := by
    -- Proof comment: when the translated threshold crosses `1/2`, the iterate-right condition
    -- splits into the two edge intervals of `[0,1)`.
    calc
      ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) z) ∈ rightHalf) ↔
          (x : ℝ) + t ∈ Set.Ico (1 / 2 : ℝ) 1 ∪ Set.Ico (3 / 2 : ℝ) 2 :=
        hz_iter
      _ ↔ (x : ℝ) ∈ Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico ((3 / 2 : ℝ) - t) 1 := by
        constructor
        · intro hmem
          rcases hmem with hmem | hmem
          · exact Or.inl <| by
              constructor
              · exact x.2.1
              · linarith [hmem.2]
          · exact Or.inr <| by
              constructor
              · linarith [hmem.1]
              · exact x.2.2
        · intro hmem
          rcases hmem with hmem | hmem
          · exact Or.inl <| by
              constructor
              · linarith [htge, hmem.1]
              · linarith [hmem.2]
          · exact Or.inr <| by
              constructor <;> linarith [hmem.1, hmem.2, ht.2]
  by_cases ht0 : t = 0
  · have ha0 : a = 0 := by
      simp [a, t, ht0]
    have ha : a ≤ (1 / 2 : ℝ) := by
      rw [ha0]
      norm_num
    rw [ite_eq_left ha]
    rw [ha0]
    constructor
    · intro hxlt
      exact False.elim ((not_lt_of_ge x.2.1) hxlt)
    · rintro ⟨hzl, hzr⟩
      have hxlt : (x : ℝ) < (1 / 2 : ℝ) := hz_notRight.mp hzl
      have hmid : (x : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := by
        simpa [t, ht0] using (hz_iter_le (by simpa [t, ht0] : t ≤ (1 / 2 : ℝ))).mp hzr
      linarith [hmid.1, hxlt]
  · have ha_eq : a = 1 - t := by
      simpa [a, t] using (Int.fract_neg ht0 : Int.fract (-((n : ℕ) * r)) = 1 - Int.fract ((n : ℕ) * r))
    by_cases htge : (1 / 2 : ℝ) ≤ t
    · have ha : a ≤ (1 / 2 : ℝ) := by
        rw [ha_eq]
        linarith
      rw [ite_eq_left ha, ha_eq]
      constructor
      · intro hxlt
        refine ⟨?_, ?_⟩
        · exact hz_notRight.mpr <| by linarith
        · exact (hz_iter_ge htge).mpr <| Or.inl ⟨x.2.1, hxlt⟩
      · rintro ⟨hzl, hzr⟩
        have hxlt_half : (x : ℝ) < (1 / 2 : ℝ) := hz_notRight.mp hzl
        rcases (hz_iter_ge htge).mp hzr with hleft | hright
        · exact hleft.2
        · linarith [hxlt_half, hright.1, ht.2]
    · have htlt : t < (1 / 2 : ℝ) := lt_of_not_ge htge
      have ht_pos : 0 < t := by
        exact lt_of_le_of_ne ht.1 (by simpa [eq_comm] using ht0)
      have ha : ¬ a ≤ (1 / 2 : ℝ) := by
        rw [ha_eq]
        linarith
      rw [ite_eq_right ha, ha_eq]
      constructor
      · intro hxlt
        by_cases hxhalf : (x : ℝ) < (1 / 2 : ℝ)
        · exact Or.inl (hz_notRight.mpr hxhalf)
        · refine Or.inr ⟨?_, ?_⟩
          · exact hz_right.mpr ⟨le_of_not_gt hxhalf, x.2.2⟩
          · exact (hz_iter_le (le_of_lt htlt)).mpr <| by
              constructor
              · linarith [le_of_not_gt hxhalf, ht_pos]
              · exact hxlt
      · intro hz
        rcases hz with hzl | ⟨hzr, hzn⟩
        · have hxlt_half : (x : ℝ) < (1 / 2 : ℝ) := hz_notRight.mp hzl
          linarith
        · have hxge_half : (1 / 2 : ℝ) ≤ (x : ℝ) := (hz_right.mp hzr).1
          have hseg : (x : ℝ) ∈ Set.Ico ((1 / 2 : ℝ) - t) (1 - t) :=
            (hz_iter_le (le_of_lt htlt)).mp hzn
          linarith [hxge_half, hseg.2]

/-- Each dense left-threshold chart ray is measurable for the
σ-algebra generated by the half-partition iterates. -/
private theorem chartPreimageIioLeftThreshold_measurable_generateFrom
    (r : ℝ) (n : ℕ) :
    MeasurableSet[MeasurableSpace.generateFrom (unitAddCircleHalfGeneratorFamily r)]
      ((fun z : UnitAddCircle ↦ (unitAddCircleChart z : ℝ)) ⁻¹'
        Set.Iio (Int.fract (-((n : ℕ) * r)))) := by
  let G := unitAddCircleHalfGeneratorFamily r
  have hleft_mem : rightHalfᶜ ∈ G := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    refine Set.mem_range.mpr ?_
    refine ⟨⟨unitAddCircleLeftHalfSet, unitAddCircleLeftHalf_mem_parts⟩, ?_⟩
    ext z
    rfl
  have hright_mem :
      (((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) ⁻¹' rightHalf) ∈ G := by
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    refine Set.mem_range.mpr ?_
    refine ⟨⟨unitAddCircleRightHalfSet, unitAddCircleRightHalf_mem_parts⟩, ?_⟩
    ext z
    rfl
  have hleft :
      MeasurableSet[MeasurableSpace.generateFrom G] rightHalfᶜ :=
    MeasurableSpace.measurableSet_generateFrom hleft_mem
  have hright :
      MeasurableSet[MeasurableSpace.generateFrom G]
        ((((fun y : UnitAddCircle ↦ y + (r : UnitAddCircle))^[n]) ⁻¹' rightHalf)) :=
    MeasurableSpace.measurableSet_generateFrom hright_mem
  -- Proof comment: the chart threshold preimage is exactly one Boolean combination of the two
  -- generator pieces from the previous lemma, so measurability is immediate.
  rw [chartPreimageIioLeftThreshold_eq_generatorPieces]
  by_cases hthreshold : Int.fract (-((n : ℕ) * r)) ≤ (1 / 2 : ℝ)
  · rw [ite_eq_left hthreshold]
    exact hleft.inter hright
  · rw [ite_eq_right hthreshold]
    simpa [compl_compl] using hleft.union (hleft.compl.inter hright)

/-- For irrational `r`, the `[0,1)` chart is measurable for the
σ-algebra generated by the half-partition iterates. -/
private theorem chartMeasurable_generateFrom_of_irrational
    (r : ℝ) (hr : Irrational r) :
    Measurable[MeasurableSpace.generateFrom (unitAddCircleHalfGeneratorFamily r),
      Subtype.instMeasurableSpace] unitAddCircleChart := by
  let leftThreshold : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
    ⟨Int.fract (-((n : ℕ) * r)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  have hdense : Dense (Set.range leftThreshold) :=
    unitAddCircleLeftThresholdDense_of_irrational r hr
  have hbase :
      Measurable[MeasurableSpace.generateFrom (unitAddCircleHalfGeneratorFamily r), borel ℝ]
        (fun z : UnitAddCircle ↦ (unitAddCircleChart z : ℝ)) := by
    change Measurable[MeasurableSpace.generateFrom (unitAddCircleHalfGeneratorFamily r), borel ℝ]
      (fun z : UnitAddCircle ↦ (unitAddCircleChart z : ℝ))
    rw [borel_eq_generateFrom_Iio ℝ]
    refine @measurable_generateFrom _ _
      (MeasurableSpace.generateFrom (unitAddCircleHalfGeneratorFamily r)) _ _ ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx0 : x ≤ (0 : ℝ)
    · -- Proof comment: the chart is nonnegative, so lower rays below `0` have empty preimage.
      have hpre :
          ((fun z : UnitAddCircle ↦ (unitAddCircleChart z : ℝ)) ⁻¹' Set.Iio x) = ∅ := by
        ext z
        constructor
        · intro hz
          exact False.elim ((not_lt_of_ge (unitAddCircleChart z).2.1) (lt_of_lt_of_le hz hx0))
        · intro hz
          exact False.elim hz
      simpa [hpre]
    · by_cases hx1 : (1 : ℝ) ≤ x
      · -- Proof comment: the chart always lands in `[0,1)`, so lower rays above `1` pull back
        -- to the whole circle.
        have hpre :
            ((fun z : UnitAddCircle ↦ (unitAddCircleChart z : ℝ)) ⁻¹' Set.Iio x) = Set.univ := by
          ext z
          constructor
          · intro _
            simp
          · intro _
            exact lt_of_lt_of_le (unitAddCircleChart z).2.2 hx1
        simpa [hpre]
      · let a : Set.Ico (0 : ℝ) 1 := ⟨x, ⟨le_of_lt (lt_of_not_ge hx0), lt_of_not_ge hx1⟩⟩
        have hIio :
            Set.Iio a = ⋃ n : {n : ℕ // leftThreshold n < a}, Set.Iio (leftThreshold n) := by
          rw [hdense.Iio_eq_biUnion a]
          ext y
          constructor
          · intro hy
            rcases Set.mem_iUnion₂.mp hy with ⟨b, hb, hy⟩
            rcases hb with ⟨hbRange, hba⟩
            rcases hbRange with ⟨n, rfl⟩
            exact Set.mem_iUnion.mpr ⟨⟨n, hba⟩, hy⟩
          · intro hy
            rcases Set.mem_iUnion.mp hy with ⟨n, hy⟩
            exact Set.mem_iUnion₂.mpr ⟨leftThreshold n.1, ⟨⟨n.1, rfl⟩, n.2⟩, hy⟩
        -- Proof comment: inside the seam-free interval `(0,1)`, the dense threshold orbit
        -- expands the real lower ray into a countable union of threshold lower rays.
        change MeasurableSet[MeasurableSpace.generateFrom (unitAddCircleHalfGeneratorFamily r)]
          (unitAddCircleChart ⁻¹' Set.Iio a)
        rw [hIio, Set.preimage_iUnion]
        refine MeasurableSet.iUnion ?_
        intro n
        change MeasurableSet[MeasurableSpace.generateFrom (unitAddCircleHalfGeneratorFamily r)]
          ((fun z : UnitAddCircle ↦ (unitAddCircleChart z : ℝ)) ⁻¹'
            Set.Iio (Int.fract (-((n.1 : ℕ) * r))))
        simpa [leftThreshold] using chartPreimageIioLeftThreshold_measurable_generateFrom r n.1
  -- Proof comment: the subtype-valued chart is measurable once its real-valued coordinate is.
  exact hbase.subtype_mk

/-- For irrational `r`, the canonical half-circle partition is a generator for the rotation
`x ↦ x + r` on `AddCircle 1`. -/
theorem halfPartition_isGenerator_add_right_of_irrational
    (r : ℝ) (hr : Irrational r) :
    IsGenerator ((· + (r : UnitAddCircle))) halfPartition := by
  let G := unitAddCircleHalfGeneratorFamily r
  let mAmbient : MeasurableSpace UnitAddCircle := inferInstance
  have hmGen_le : MeasurableSpace.generateFrom G ≤ mAmbient := by
    -- Proof comment: every generator is an iterate-preimage of one measurable atom of the
    -- half-circle partition, hence already measurable in the ambient circle σ-algebra.
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    rcases Set.mem_iUnion.mp hs with ⟨n, hs⟩
    rcases Set.mem_range.mp hs with ⟨A, rfl⟩
    exact A.1.2.preimage
      (Measurable.iterate
        (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n)
  have hchart :
      Measurable[MeasurableSpace.generateFrom G, Subtype.instMeasurableSpace]
        unitAddCircleChart :=
    chartMeasurable_generateFrom_of_irrational r hr
  have hdecodeMeas :
      Measurable[MeasurableSpace.generateFrom G, mAmbient] fun z : UnitAddCircle ↦
        ((((unitAddCircleChart z : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle)) := by
    -- Proof comment: compose the measurable chart with the measurable quotient map `ℝ →
    -- AddCircle 1` to obtain a measurable map back to the ambient circle.
    exact (AddCircle.measurable_mk'.comp measurable_subtype_coe).comp hchart
  have hdecodeEqId :
      (fun z : UnitAddCircle ↦
        ((((unitAddCircleChart z : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle))) = id := by
    -- Proof comment: decoding the normalized chart is literally the identity on the circle.
    funext z
    simpa [id] using unitAddCircleChart_roundtrip z
  have hambient_le : mAmbient ≤ MeasurableSpace.generateFrom G := by
    -- Proof comment: since the measurable chart-decoder is the identity, every ambient
    -- measurable set pulls back to a set in the generated σ-algebra.
    have hcomap :
        MeasurableSpace.comap
            (fun z : UnitAddCircle ↦
              ((((unitAddCircleChart z : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle)))
            mAmbient ≤
          MeasurableSpace.generateFrom G :=
      (hdecodeMeas.comap_le :
        MeasurableSpace.comap
            (fun z : UnitAddCircle ↦
              ((((unitAddCircleChart z : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle)))
            mAmbient ≤
          MeasurableSpace.generateFrom G)
    rw [hdecodeEqId, MeasurableSpace.comap_id] at hcomap
    exact hcomap
  exact le_antisymm hmGen_le hambient_le

/-- For an irrational rotation, unions of half-partition block atoms approximate any
measurable event in standard volume. -/
private theorem existsUnionHalfBlockAtomsSymmDiffLt_of_irrational
    (r : ℝ) (hr : Irrational r) {s : Set UnitAddCircle} (hs : MeasurableSet s) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ approx :
      BlockApproximationData
        (measurePreserving_add_right volume (r : UnitAddCircle)).measurable halfPartition,
      BlockApproximationGood volume
        (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
        halfPartition s ε approx :=
  exists_blockApproximation_of_isGenerator volume
    (measurePreserving_add_right volume (r : UnitAddCircle)).measurable halfPartition
    (halfPartition_isGenerator_add_right_of_irrational r hr) hs hε

/-- The comparison sequence `log (2 n) / n` tends to `0` along
positive integers. -/
private theorem tendsto_log_two_mul_div_atTop_zero :
    Tendsto (fun n : ℕ+ => Real.log (2 * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp :
      Tendsto (fun x : ℝ => Real.log (2 * x) / (2 * x)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ => 2 * x) atTop atTop := by
      simpa using
        (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop).const_mul_atTop
          (show 0 < (2 : ℝ) by norm_num)
    exact hbase.comp hmul
  have hscaled :
      Tendsto (fun x : ℝ => 2 * (Real.log (2 * x) / (2 * x))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hcomp
  have hEq :
      (fun x : ℝ => Real.log (2 * x) / x) =
        fun x : ℝ => 2 * (Real.log (2 * x) / (2 * x)) := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · field_simp [hx]
  have hreal :
      Tendsto (fun x : ℝ => Real.log (2 * x) / x) atTop (𝓝 0) := by
    rw [hEq]
    exact hscaled
  have hpnat_cast :
      Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  exact hreal.comp hpnat_cast

/-- If `r` is irrational, then the dynamical entropy of the
canonical
half-circle partition is `0`. -/
theorem halfPartition_dynamicalEntropy_add_right_eq_zero_of_irrational
    (r : ℝ) (hr : Irrational r) :
    h(volume, ((· + (r : UnitAddCircle))),
      (measurePreserving_add_right volume (r : UnitAddCircle)).measurable;
      halfPartition) = 0 := by
  classical
  let S : Set EReal :=
    Set.range fun n : ℕ+ ↦
      (halfPartition.block
          ((· + (r : UnitAddCircle)))
          (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).partitionEntropy
        volume * (((n : ℕ) : EReal)⁻¹)
  rw [MeasurableFinpartition.dynamicalEntropy_def]
  change sInf S = 0
  have hterm_nonneg :
      ∀ a ∈ S, 0 ≤ a := by
    rintro _ ⟨n, rfl⟩
    -- Proof comment: both the block entropy and the normalizing factor are nonnegative.
    refine mul_nonneg ?_ ?_
    · simpa [MeasurableFinpartition.partitionEntropy_def] using
        entropy_nonneg
          ((halfPartition.block
              ((· + (r : UnitAddCircle)))
              (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).toPMF
            volume)
    · positivity
  have hterm_upper (n : ℕ+) :
      (halfPartition.block
          ((· + (r : UnitAddCircle)))
          (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).partitionEntropy
        volume * (((n : ℕ) : EReal)⁻¹) ≤
        ((Real.log (2 * (n : ℝ)) / (n : ℝ) : ℝ) : EReal) := by
    have hpart_upper :
        (halfPartition.block
            ((· + (r : UnitAddCircle)))
            (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).partitionEntropy
          volume ≤
          (Real.log (2 * (n : ℝ)) : EReal) := by
      have hparts_nonempty :
          Nonempty
            ((halfPartition.block
                ((· + (r : UnitAddCircle)))
                (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).parts) :=
        ⟨(halfPartition.block
            ((· + (r : UnitAddCircle)))
            (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).toSimpleFunc 0⟩
      rw [MeasurableFinpartition.partitionEntropy_def]
      calc
        entropy
            ((halfPartition.block
                ((· + (r : UnitAddCircle)))
                (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).toPMF
              volume) ≤
            Real.log
              (Fintype.card
                (halfPartition.block
                  ((· + (r : UnitAddCircle)))
                  (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).parts) :=
          entropy_le_log_card _
        _ ≤ Real.log (2 * (n : ℝ)) := by
            have hcard_pos :
                0 <
                  (Fintype.card
                    ((halfPartition.block
                        ((· + (r : UnitAddCircle)))
                        (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
                        n).parts) : ℝ) := by
              exact_mod_cast Fintype.card_pos_iff.mpr hparts_nonempty
            have hcard_le :
                (Fintype.card
                  ((halfPartition.block
                      ((· + (r : UnitAddCircle)))
                      (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
                      n).parts) : ℝ) ≤
                  2 * (n : ℝ) := by
              let blockParts :=
                (halfPartition.block
                  ((· + (r : UnitAddCircle)))
                  (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).parts
              have hcard_le_nat : Nat.card blockParts ≤ 2 * (n : ℕ) :=
                card_halfPartition_block_le_two_mul r n
              simpa [blockParts, Nat.card_eq_fintype_card] using
                (show (((Nat.card blockParts : ℕ) : ℝ)) ≤ (((2 * (n : ℕ) : ℕ) : ℝ)) by
                  exact_mod_cast hcard_le_nat)
            exact_mod_cast Real.log_le_log hcard_pos hcard_le
    calc
      (halfPartition.block
          ((· + (r : UnitAddCircle)))
          (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).partitionEntropy
        volume * (((n : ℕ) : EReal)⁻¹) ≤
          (Real.log (2 * (n : ℝ)) : EReal) * (((n : ℕ) : EReal)⁻¹) := by
            exact mul_le_mul_of_nonneg_right hpart_upper (by positivity)
      _ = ((Real.log (2 * (n : ℝ)) / (n : ℝ) : ℝ) : EReal) := by
          have hnat_inv :
              (((n : ℕ) : EReal)⁻¹) = ((((n : ℝ))⁻¹ : ℝ) : EReal) := by
            rw [show ((n : ℕ) : EReal) = ((n : ℝ) : EReal) by norm_num]
            rw [← EReal.coe_inv (n : ℝ)]
          calc
            (Real.log (2 * (n : ℝ)) : EReal) * (((n : ℕ) : EReal)⁻¹) =
                (Real.log (2 * (n : ℝ)) : EReal) * ((((n : ℝ))⁻¹ : ℝ) : EReal) := by
                  rw [hnat_inv]
            _ = ((Real.log (2 * (n : ℝ)) * (n : ℝ)⁻¹ : ℝ) : EReal) := by
                  rw [← EReal.coe_mul]
            _ = ((Real.log (2 * (n : ℝ)) / (n : ℝ) : ℝ) : EReal) := by
                  simp [one_div, div_eq_mul_inv]
  have hsmall_term :
      ∀ w, 0 < w → ∃ a ∈ S, a < w := by
    intro w hw
    by_cases hw_top : w = ⊤
    · refine ⟨(halfPartition.block
          ((· + (r : UnitAddCircle)))
          (measurePreserving_add_right volume (r : UnitAddCircle)).measurable
          (1 : ℕ+)).partitionEntropy volume * (((1 : ℕ) : EReal)⁻¹),
          Set.mem_range.mpr ⟨(1 : ℕ+), rfl⟩, ?_⟩
      have hfinite :
          (((Real.log (2 * ((1 : ℕ+) : ℝ)) / ((1 : ℕ+) : ℝ) : ℝ) : EReal)) < ⊤ := by
        simp
      simpa [hw_top] using lt_of_le_of_lt (hterm_upper (1 : ℕ+)) hfinite
    · have hw_bot : w ≠ ⊥ := by
        exact ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) hw.le)
      have hw_real : 0 < w.toReal := EReal.toReal_pos hw hw_top
      have hsmall_real :
          ∀ᶠ n : ℕ+ in atTop, Real.log (2 * (n : ℝ)) / (n : ℝ) < w.toReal := by
        exact tendsto_log_two_mul_div_atTop_zero.eventually (Iio_mem_nhds hw_real)
      rcases Filter.eventually_atTop.1 hsmall_real with ⟨n, hn⟩
      refine ⟨(halfPartition.block
          ((· + (r : UnitAddCircle)))
          (measurePreserving_add_right volume (r : UnitAddCircle)).measurable n).partitionEntropy
            volume * (((n : ℕ) : EReal)⁻¹), Set.mem_range.mpr ⟨n, rfl⟩, ?_⟩
      have hbound_real : Real.log (2 * (n : ℝ)) / (n : ℝ) < w.toReal := hn n le_rfl
      have hbound : (((Real.log (2 * (n : ℝ)) / (n : ℝ) : ℝ) : EReal)) < w := by
        rw [← EReal.coe_toReal hw_top hw_bot]
        exact_mod_cast hbound_real
      exact lt_of_le_of_lt (hterm_upper n) hbound
  -- Proof comment: the `2 n` block bound reduces the entropy-rate estimate to the standard
  -- comparison sequence `log (2 n) / n`, whose limit is `0`.
  exact sInf_eq_of_forall_ge_of_forall_gt_exists_lt hterm_nonneg hsmall_term

/-- If `r` is irrational, then the Kolmogorov--Sinai entropy of the rotation
`x ↦ x + r` on `AddCircle 1` is `0`. -/
theorem kolmogorovSinai_add_right_eq_zero_of_irrational
    (r : ℝ) (hr : Irrational r) :
    h(volume, ((· + (r : UnitAddCircle))),
      (measurePreserving_add_right volume (r : UnitAddCircle)).measurable) = 0 := by
  have hgen :
      IsGenerator ((· + (r : UnitAddCircle))) halfPartition :=
    halfPartition_isGenerator_add_right_of_irrational r hr
  -- Proof comment: the generator bridge reduces Kolmogorov--Sinai entropy to the dynamical
  -- entropy of the half-circle partition, already computed above.
  rw [kolmogorovSinai_eq_dynamicalEntropy_of_isGenerator (P := volume)
    (hτ := measurePreserving_add_right volume (r : UnitAddCircle))
    (part := halfPartition) hgen]
  exact halfPartition_dynamicalEntropy_add_right_eq_zero_of_irrational r hr

end UnitAddCircle
