/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Algebra.BigOperators.Fin

/-!
# Natural-valued random sums

At each sample point, the random count determines how many terms of a
natural-valued sequence are added. A measurable count and measurable
summands give a measurable sum. The proof decomposes each level set of
the random sum by the count and uses measurability of the fixed-length
finite sums on those pieces.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 3.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The `ℕ`-valued random sum obtained by adding the first `T ω` entries of the sequence
`X`. -/
@[expose]
noncomputable def natRandomSum (T : Ω → ℕ) (X : ℕ → Ω → ℕ) : Ω → ℕ :=
  fun ω ↦ Finset.sum (Finset.range (T ω)) (fun i ↦ X i ω)

-- Proof sketch: unfold `natRandomSum`; the value is definitionally the finite sum over
-- `Finset.range (T ω)`.
/-- The random sum evaluates to the finite sum of the first `T ω` entries of `X`. -/
theorem natRandomSum_apply (T : Ω → ℕ) (X : ℕ → Ω → ℕ) (ω : Ω) :
    natRandomSum T X ω = Finset.sum (Finset.range (T ω)) (fun i ↦ X i ω) := by
  -- This is just the defining equation of `natRandomSum`.
  rfl

-- Proof sketch: for each `n`, the restriction of `natRandomSum T X` to the event `{ω | T ω = n}`
-- agrees with the measurable finite sum `ω ↦ ∑ i in Finset.range n, X i ω`; then glue these
-- countably many measurable pieces together using the measurability of `T`.
/-- A random sum with a measurable counting variable and measurable summands is measurable. -/
theorem measurable_natRandomSum (T : Ω → ℕ) (hT_meas : Measurable T) (X : ℕ → Ω → ℕ)
    (hX_meas : ∀ n, Measurable (X n)) :
    Measurable (natRandomSum T X) := by
  -- Since the codomain is countable, it suffices to show that every singleton fiber is
  -- measurable, and each fiber splits according to the value of `T`.
  refine measurable_to_countable' ?_
  intro k
  have h_preimage :
      (natRandomSum T X) ⁻¹' {k} =
        ⋃ n : ℕ, ({ω | T ω = n} ∩ {ω | ∑ i : Fin n, X i ω = k}) := by
    ext ω
    constructor
    · intro hω
      refine Set.mem_iUnion.2 ⟨T ω, ?_⟩
      constructor
      · simp
      · have hsum : ∑ i : Fin (T ω), X i ω = natRandomSum T X ω := by
          simpa [natRandomSum_apply] using
            (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X i ω) (T ω))
        exact hsum.trans hω
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hnT, hnk⟩
      have hnT' : T ω = n := by
        simpa using hnT
      have hnk' : ∑ i : Fin n, X i ω = k := by
        simpa using hnk
      have hsum_range :
          (∑ i : Fin n, X i ω) = Finset.sum (Finset.range n) (fun i ↦ X i ω) := by
        simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X i ω) n)
      have hnat : natRandomSum T X ω = Finset.sum (Finset.range n) (fun i ↦ X i ω) := by
        calc
          natRandomSum T X ω = Finset.sum (Finset.range (T ω)) (fun i ↦ X i ω) := by
            rw [natRandomSum_apply]
          _ = Finset.sum (Finset.range n) (fun i ↦ X i ω) := by
            simpa [hnT']
      have hsum : ∑ i : Fin n, X i ω = natRandomSum T X ω := by
        exact hsum_range.trans hnat.symm
      exact hsum.symm.trans hnk'
  rw [h_preimage]
  refine MeasurableSet.iUnion ?_
  intro n
  have hsum_meas : Measurable (fun ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_fun_sum Finset.univ (fun i _ ↦ hX_meas i)
  refine (hT_meas (measurableSet_singleton n)).inter ?_
  exact hsum_meas (measurableSet_singleton k)

end ProbabilityTheory
