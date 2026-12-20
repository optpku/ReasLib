/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Absolute summability for signed measures

Total variation bounds the absolute values of a signed measure on a
disjoint sequence of measurable sets. Those values are absolutely
summable, and their absolute tail sums tend to zero.

Countable subadditivity can fail for overlapping sets. For the negative
Dirac measure, listing its singleton support twice gives a sum strictly
below the signed mass of the union.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
-/

public section

open Set Filter
open scoped Topology

namespace MeasureTheory.SignedMeasure

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

private theorem abs_apply_le_totalVariation_real
    (φ : SignedMeasure Ω) {A : Set Ω} (hA : MeasurableSet A) :
    |φ A| ≤ φ.totalVariation.real A := by
  have hφ' :
      φ.toJordanDecomposition.toSignedMeasure A =
        φ.toJordanDecomposition.posPart.real A - φ.toJordanDecomposition.negPart.real A := by
    simpa [JordanDecomposition.toSignedMeasure] using
      (show
        (φ.toJordanDecomposition.posPart.toSignedMeasure -
            φ.toJordanDecomposition.negPart.toSignedMeasure) A =
          φ.toJordanDecomposition.posPart.real A - φ.toJordanDecomposition.negPart.real A from
        Measure.toSignedMeasure_sub_apply hA)
  have hφ : φ A = φ.toJordanDecomposition.posPart.real A - φ.toJordanDecomposition.negPart.real A := by
    rw [toSignedMeasure_toJordanDecomposition] at hφ'
    exact hφ'
  have htv : φ.totalVariation.real A =
      φ.toJordanDecomposition.posPart.real A + φ.toJordanDecomposition.negPart.real A := by
    have htv' :
        (φ.toJordanDecomposition.posPart + φ.toJordanDecomposition.negPart).real A =
          φ.toJordanDecomposition.posPart.real A + φ.toJordanDecomposition.negPart.real A :=
      measureReal_add_apply
    simpa [SignedMeasure.totalVariation] using htv'
  have hpos : 0 ≤ φ.toJordanDecomposition.posPart.real A := by simp
  have hneg : 0 ≤ φ.toJordanDecomposition.negPart.real A := by simp
  rw [hφ, htv]
  simpa [abs_of_nonneg hpos, abs_of_nonneg hneg] using
    abs_sub (φ.toJordanDecomposition.posPart.real A) (φ.toJordanDecomposition.negPart.real A)

/-- On a pairwise disjoint sequence of measurable sets, the values of a signed measure
are absolutely summable. -/
theorem summable_abs_of_pairwise_disjoint
    (φ : SignedMeasure Ω) (A : ℕ → Set Ω) (hmeas : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    Summable (fun n ↦ |φ (A n)|) := by
  have htv_eq : φ.totalVariation (⋃ n, A n) = ∑' n, φ.totalVariation (A n) :=
    measure_iUnion hdisj hmeas
  have htv : Summable (fun n ↦ φ.totalVariation.real (A n)) := by
    have hne : φ.totalVariation (⋃ n, A n) ≠ ⊤ := by
      change
        φ.toJordanDecomposition.posPart (⋃ n, A n) +
            φ.toJordanDecomposition.negPart (⋃ n, A n) ≠
          ⊤
      have := ENNReal.add_ne_top.2
        ⟨(measure_lt_top φ.toJordanDecomposition.posPart (⋃ n, A n)).ne,
          (measure_lt_top φ.toJordanDecomposition.negPart (⋃ n, A n)).ne⟩
      exact this
    refine ENNReal.summable_toReal ?_
    rw [← htv_eq]
    exact hne
  refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_) htv
  exact abs_apply_le_totalVariation_real φ (hmeas n)

/-- For a pairwise disjoint sequence of measurable sets, the tails of the series of
absolute signed-measure values tend to zero. -/
theorem tendsto_abs_tail_of_pairwise_disjoint
    (φ : SignedMeasure Ω) (A : ℕ → Set Ω) (hmeas : ∀ n, MeasurableSet (A n))
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    Tendsto (fun n ↦ ∑' k : ℕ, |φ (A (k + n))|) atTop (𝓝 0) := by
  exact _root_.tendsto_sum_nat_add (fun n ↦ |φ (A n)|)

/-- Signed measures need not be σ-subadditive. There is a measurable sequence with summable
signed-measure values whose union has strictly larger signed mass than the series sum. -/
theorem exists_not_sigmaSubadditive :
    ∃ (X : Type u) (_ : MeasurableSpace X) (φ : SignedMeasure X) (A : ℕ → Set X),
      (∀ n, MeasurableSet (A n)) ∧
        Summable (fun n ↦ φ (A n)) ∧
          φ (⋃ n, A n) > ∑' n, φ (A n) := by
  let φ : SignedMeasure (PUnit.{u + 1}) := -(Measure.dirac PUnit.unit).toSignedMeasure
  let A : ℕ → Set (PUnit.{u + 1}) :=
    fun n ↦ if n = 0 then Set.univ else if n = 1 then Set.univ else ∅
  have hsum : HasSum (fun n ↦ φ (A n)) (φ Set.univ + φ Set.univ) := by
    have hfun : (fun n ↦ φ (A n)) =
        fun n ↦ (if n = 0 then φ Set.univ else 0) + if n = 1 then φ Set.univ else 0 := by
      funext n
      by_cases h0 : n = 0
      · simp [A, h0]
      · by_cases h1 : n = 1
        · simp [A, h1]
        · simp [A, h0, h1]
    rw [hfun]
    exact (hasSum_ite_eq 0 (φ Set.univ)).add (hasSum_ite_eq 1 (φ Set.univ))
  refine ⟨PUnit.{u + 1}, inferInstance, φ, A, ?_⟩
  constructor
  · intro n
    by_cases h0 : n = 0
    · simp [A, h0]
    · by_cases h1 : n = 1
      · simp [A, h1]
      · simp [A, h0, h1]
  constructor
  · exact hsum.summable
  · have hAuniv : (⋃ n, A n) = Set.univ := by
      exact Set.eq_univ_iff_forall.2 fun x ↦ mem_iUnion.2 ⟨0, by simp [A]⟩
    rw [hAuniv, hsum.tsum_eq]
    have hmass : φ Set.univ = -1 := by
      rw [show φ Set.univ = -((Measure.dirac (PUnit.unit : PUnit.{u + 1})).toSignedMeasure
        Set.univ) from rfl, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
      simp [measureReal_def, Measure.dirac_apply_of_mem (Set.mem_univ PUnit.unit)]
    rw [hmass]
    norm_num

end MeasureTheory.SignedMeasure
