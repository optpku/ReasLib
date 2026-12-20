/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric bounds for countable unions

If each set in an encodable family has measure below
`c / 2 ^ Encodable.encode i` for a nonnegative `c`, the union has measure
at most `2 * c`. Countable subadditivity and injectivity of the encoding
bound the measure by the full geometric series.
-/

public section

open MeasureTheory

/-- If the measures of an encodable family of sets are each strictly below the geometric
budget indexed by their encodings, the union has measure at most twice the nonnegative
budget coefficient. -/
lemma MeasureTheory.Measure.iUnion_le_of_geometric_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*} [Encodable ι]
    {s : ι → Set X} {c : ℝ}
    (hc : 0 ≤ c)
    (hs : ∀ i : ι, μ (s i) < ENNReal.ofReal (c / 2 ^ Encodable.encode i)) :
    μ (⋃ i, s i) ≤ ENNReal.ofReal (2 * c) := by
  have hgeom_nat :
      (fun n : ℕ ↦ (2 * c) / 2 / 2 ^ n) = fun n : ℕ ↦ c / 2 ^ n := by
    funext n
    ring_nf
  have hsummable_nat : Summable (fun n : ℕ ↦ c / 2 ^ n) := by
    simpa [hgeom_nat] using (summable_geometric_two' (2 * c))
  have hsummable_idx : Summable (fun i : ι ↦ c / 2 ^ Encodable.encode i) := by
    exact hsummable_nat.comp_injective Encodable.encode_injective
  have hreal_le :
      (∑' i : ι, c / 2 ^ Encodable.encode i) ≤ ∑' n : ℕ, c / 2 ^ n :=
    tsum_comp_le_tsum_of_inj hsummable_nat (by
      intro n
      positivity) Encodable.encode_injective
  have htsum_nat : ∑' n : ℕ, c / 2 ^ n = 2 * c := by
    simpa [hgeom_nat] using (tsum_geometric_two' (2 * c))
  calc
    μ (⋃ i, s i) ≤ ∑' i : ι, μ (s i) := measure_iUnion_le _
    _ ≤ ∑' i : ι, ENNReal.ofReal (c / 2 ^ Encodable.encode i) := by
      exact ENNReal.tsum_le_tsum fun i ↦ (hs i).le
    _ = ENNReal.ofReal (∑' i : ι, c / 2 ^ Encodable.encode i) := by
      symm
      exact ENNReal.ofReal_tsum_of_nonneg (by
        intro i
        positivity) hsummable_idx
    _ ≤ ENNReal.ofReal (∑' n : ℕ, c / 2 ^ n) := ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (2 * c) := by rw [htsum_nat]
