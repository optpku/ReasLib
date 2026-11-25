/-
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.Induced
import Mathlib.MeasureTheory.OuterMeasure.OfFunction

public section

open scoped ENNReal

namespace MeasureTheory

/-- If a set function is defined on a family containing the empty set and takes value zero there,
the induced outer measure of `A` is the infimum of the sums of the function over countable covers
of `A` by members of that family. -/
theorem inducedOuterMeasure_eq_iInf_coverings {α : Type*} {P : Set α → Prop}
    (m : ∀ s : Set α, P s → ℝ≥0∞) (h0 : P ∅) (hm0 : m ∅ h0 = 0) (A : Set α) :
    inducedOuterMeasure m h0 hm0 A =
      ⨅ (cover : ℕ → Set α) (hc : ∀ n, P (cover n)) (_ : A ⊆ ⋃ n, cover n),
        ∑' n, m (cover n) (hc n) := by
  rw [inducedOuterMeasure, OuterMeasure.ofFunction_eq_iInf_mem
    (m := extend m) (m_empty := extend_empty h0 hm0) (P := P)
    (m_top := fun _ hs ↦ extend_eq_top m hs)]
  refine iInf_congr fun cover ↦ ?_
  refine iInf_congr_Prop Iff.rfl fun hc ↦ ?_
  refine iInf_congr_Prop Iff.rfl fun _ ↦ ?_
  refine congrArg (fun f : ℕ → ℝ≥0∞ ↦ ∑' n, f n) ?_
  funext n
  exact extend_eq m (hc n)

end MeasureTheory
