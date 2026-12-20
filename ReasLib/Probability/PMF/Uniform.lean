/-
Source: https://github.com/leanprover-community/mathlib4
-/

/-
Copyright (c) 2024 Josha Dekker. All rights reserved.
Authors of the Mathlib source: Josha Dekker, Devon Tuma, Kexing Ying.

Adapted from Mathlib's former PMF uniform distributions, released under Apache 2.0.
Source: Mathlib/Probability/Distributions/Uniform.lean at 81a5d257c8e410db227a6665ed08f64fea08e997.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PMF

variable {α : Type*}

/-- The uniform probability mass function on a nonempty finite set. -/
noncomputable def uniformOnFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero) (ENNReal.natCast_ne_top _)
  · intro a ha
    simp [ha]

open scoped Classical in
@[simp] theorem uniformOnFinset_apply (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformOnFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

theorem uniformOnFinset_apply_of_mem {s : Finset α} (hs : s.Nonempty) {a : α} (ha : a ∈ s) :
    uniformOnFinset s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  classical
  simp [ha]

theorem uniformOnFinset_apply_of_notMem {s : Finset α} (hs : s.Nonempty) {a : α} (ha : a ∉ s) :
    uniformOnFinset s hs a = 0 := by
  classical
  simp [ha]

theorem support_uniformOnFinset (s : Finset α) (hs : s.Nonempty) :
    (uniformOnFinset s hs).support = (s : Set α) := by
  classical
  ext a
  rw [mem_support_iff]
  change uniformOnFinset s hs a ≠ 0 ↔ a ∈ s
  by_cases ha : a ∈ s
  · rw [uniformOnFinset_apply_of_mem hs ha]
    exact iff_of_true (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ha
  · rw [uniformOnFinset_apply_of_notMem hs ha]
    simp [ha]

/-- The uniform probability mass function on a nonempty finite type. -/
noncomputable def uniformOnFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformOnFinset Finset.univ Finset.univ_nonempty

@[simp] theorem uniformOnFintype_apply [Fintype α] [Nonempty α] (a : α) :
    uniformOnFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  simp [uniformOnFintype]

theorem toMeasure_uniformOnFintype_apply [Fintype α] [Nonempty α] [MeasurableSpace α]
    (s : Set α) (hs : MeasurableSet s) [Fintype s] :
    (uniformOnFintype α).toMeasure s = (Fintype.card s : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [toMeasure_apply_eq_toOuterMeasure_apply _ hs, toOuterMeasure_apply, tsum_fintype,
    Fintype.card_subtype]
  simp only [Set.indicator_apply, uniformOnFintype_apply, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end PMF
