/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.TFAE
import ReasLib.MeasureTheory.MeasurableSpace.Generate

/-!
# Complementing independent events

Complementing any selection of events in an indexed family preserves and
reflects joint independence. Each event and its complement generate the same
sigma-algebra. Thus independence of the original family is equivalent to
independence after some selection of complements, and to independence after
every selection.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u v

/-- The family obtained from `A` by replacing `A i` with its complement whenever `α i = true`. -/
@[expose] def complEventFamily {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    (A : ι → Set Ω) (α : ι → Bool) : ι → Set Ω :=
  fun i ↦ if α i then (A i)ᶜ else A i

/-- At index `i`, the family selected by `α` has value `(A i)ᶜ` if `α i` is true and `A i`
otherwise. -/
theorem complEventFamily_apply {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    (A : ι → Set Ω) (α : ι → Bool) (i : ι) :
    complEventFamily A α i = if α i then (A i)ᶜ else A i := by
  rfl

/-- Complementing the events selected by `α` preserves and reflects indexed independence under
the measure `μ`. -/
theorem iIndepSet_complEventFamily_iff {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    (A : ι → Set Ω) (α : ι → Bool) (μ : Measure Ω := by volume_tac) :
    iIndepSet (complEventFamily A α) μ ↔ iIndepSet A μ := by
  -- Independence of a family of events depends only on their singleton-generated σ-algebras.
  rw [iIndepSet_iff_iIndep, iIndepSet_iff_iIndep]
  have hgen :
      (fun i ↦ MeasurableSpace.generateFrom {complEventFamily A α i}) =
        fun i ↦ MeasurableSpace.generateFrom {A i} := by
    funext i
    by_cases hα : α i
    · trans MeasurableSpace.generateFrom {(A i)ᶜ}
      · rw [complEventFamily_apply]
        simp [hα]
      · exact MeasurableSpace.generateFrom_singleton_compl (A i)
    · rw [complEventFamily_apply]
      simp [hα]
  rw [hgen]

/-- Under `μ`, the events `A i` are independent if and only if they are independent after some
selection of complements, equivalently after every such selection. -/
theorem iIndepSet_tfae_complEventFamily {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
    (A : ι → Set Ω) (μ : Measure Ω := by volume_tac) :
    List.TFAE
      [ iIndepSet A μ
      , ∃ α : ι → Bool, iIndepSet (complEventFamily A α) μ
      , ∀ α : ι → Bool, iIndepSet (complEventFamily A α) μ
      ] := by
  tfae_have 1 → 3 := by
    intro hA α
    exact (iIndepSet_complEventFamily_iff A α μ).2 hA
  tfae_have 3 → 2 := by
    intro hA
    -- Select the mask that leaves every event unchanged.
    exact ⟨fun _ ↦ false, hA (fun _ ↦ false)⟩
  tfae_have 2 → 1 := by
    rintro ⟨α, hα⟩
    exact (iIndepSet_complEventFamily_iff A α μ).1 hα
  tfae_finish

end ProbabilityTheory
