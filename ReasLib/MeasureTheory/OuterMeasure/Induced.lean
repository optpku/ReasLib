/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.Induced
public import ReasLib.MeasureTheory.SetFunction
import Mathlib.MeasureTheory.OuterMeasure.OfFunction

/-!
# Outer measures induced by set functions

A set function defined on a family containing the empty set and vanishing
there induces an outer measure. Its value on any set is the infimum of the
sums over countable covers by members of the family. This value is bounded
above by the original value on each member of the family, with equality
when the set function is countably subadditive.
-/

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

namespace MeasureTheory.SetFunction

variable {Ω : Type*}

/-- For a set function on a class containing `∅` and vanishing there, the induced outer
measure of a class member is bounded above by its original value because it covers itself. -/
lemma inducedOuterMeasure_le_of_mem
    (𝒜 : Set (Set Ω)) (μ : Subtype (fun s : Set Ω ↦ s ∈ 𝒜) → ℝ≥0∞)
    (h_empty : ∅ ∈ 𝒜) (hμ_empty : μ ⟨∅, h_empty⟩ = 0) {A : Set Ω} (hA : A ∈ 𝒜) :
    inducedOuterMeasure (fun s hs ↦ μ ⟨s, hs⟩) h_empty hμ_empty A ≤ μ ⟨A, hA⟩ := by
  -- Use the singleton cover coming from `OuterMeasure.ofFunction_le`.
  simpa [MeasureTheory.inducedOuterMeasure, MeasureTheory.extend_eq (m := fun s hs ↦ μ ⟨s, hs⟩) hA]
    using
      (MeasureTheory.OuterMeasure.ofFunction_le
        (m := MeasureTheory.extend (fun s hs ↦ μ ⟨s, hs⟩))
        (m_empty := MeasureTheory.extend_empty h_empty hμ_empty) A)

/-- For a `σ`-subadditive set function on a class containing `∅` and vanishing there, every
countable cover by class members has cost at least the original value of the covered class
member. Its induced outer measure therefore also bounds that value from above. -/
lemma le_inducedOuterMeasure_of_sigmaSubadditive
    (𝒜 : Set (Set Ω)) (μ : Subtype (fun s : Set Ω ↦ s ∈ 𝒜) → ℝ≥0∞)
    (h_empty : ∅ ∈ 𝒜) (hμ_empty : μ ⟨∅, h_empty⟩ = 0)
    (hμσ : MeasureTheory.SetFunction.IsSigmaSubadditive 𝒜 μ) {A : Set Ω} (hA : A ∈ 𝒜) :
    μ ⟨A, hA⟩ ≤ inducedOuterMeasure (fun s hs ↦ μ ⟨s, hs⟩) h_empty hμ_empty A := by
  -- Rewrite the induced outer measure as the infimum over all admissible countable covers.
  rw [MeasureTheory.inducedOuterMeasure_eq_iInf_coverings
    (P := fun s ↦ s ∈ 𝒜) (m := fun s hs ↦ μ ⟨s, hs⟩) h_empty hμ_empty A]
  -- It is enough to bound the value of `A` by each candidate cover-sum.
  refine le_iInf fun cover ↦ le_iInf fun hcover ↦ le_iInf fun hAcover ↦ ?_
  -- Apply `σ`-subadditivity to the subtype-valued version of the cover.
  simpa using hμσ.le_tsum ⟨A, hA⟩ (fun n ↦ ⟨cover n, hcover n⟩) hAcover

-- Proof sketch: the singleton cover `{A}` gives the inequality `≤`; for the reverse inequality,
-- use `MeasureTheory.SetFunction.IsSigmaSubadditive.le_tsum` on every countable cover of `A`
-- by sets in `𝒜` and compare with the infimum formula from
-- `MeasureTheory.inducedOuterMeasure_eq_iInf_coverings`.
/-- A `σ`-subadditive set function on a class containing `∅` and vanishing there agrees
with its induced outer measure on every class member. -/
theorem inducedOuterMeasure_eq_of_sigmaSubadditive
    (𝒜 : Set (Set Ω)) (μ : Subtype (fun s : Set Ω ↦ s ∈ 𝒜) → ℝ≥0∞)
    (h_empty : ∅ ∈ 𝒜) (hμ_empty : μ ⟨∅, h_empty⟩ = 0)
    (hμσ : MeasureTheory.SetFunction.IsSigmaSubadditive 𝒜 μ) {A : Set Ω} (hA : A ∈ 𝒜) :
    inducedOuterMeasure (fun s hs ↦ μ ⟨s, hs⟩) h_empty hμ_empty A = μ ⟨A, hA⟩ := by
  -- Compare the induced outer measure with `μ` via the two covering inequalities.
  refine le_antisymm ?_ ?_
  · -- The singleton cover `{A}` gives the easy upper bound.
    exact inducedOuterMeasure_le_of_mem 𝒜 μ h_empty hμ_empty hA
  · -- Every countable cover of `A` has total weight at least `μ(A)` by `σ`-subadditivity.
    exact le_inducedOuterMeasure_of_sigmaSubadditive 𝒜 μ h_empty hμ_empty hμσ hA

end MeasureTheory.SetFunction
