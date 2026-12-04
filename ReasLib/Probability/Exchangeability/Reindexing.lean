/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Exchangeability
public import ReasLib.Analysis.FunctionSymmetry.CoordinatePermutation
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin

/-!
# Reindexing exchangeable families

Under a finite measure, the law on the product space of a countably
indexed exchangeable family is invariant under injective reindexing
into the same index type. For sequences this includes finite prefix
permutations and strictly increasing subsequences. Conversely, invariance
of the full sequence law under every injective reindexing implies
exchangeability.

The coordinate process on sequence space is exchangeable under the
pushforward of the original measure by the sample map.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

public section

open MeasureTheory ProbabilityTheory

namespace IsExchangeable

variable {I Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} {X : I → Ω → E}

/-- The sample map of an exchangeable family indexed by a countable type is almost everywhere
measurable into the product space. -/
theorem aemeasurable_swap [Countable I] (hX : IsExchangeable X μ) :
    AEMeasurable (Function.swap X) μ :=
  aemeasurable_pi_lambda _ fun i ↦ (hX.identDistrib i i).aemeasurable_snd

/-- The coordinate process on sequence space is exchangeable under the pushforward law of
the sample map of an exchangeable sequence. -/
theorem isExchangeable_eval_map_swap {X : ℕ → Ω → E} (hX : IsExchangeable X μ) :
    IsExchangeable (Function.eval : ℕ → (ℕ → E) → E) (μ.map (Function.swap X)) := by
  intro n u σ
  let f : (ℕ → E) → Fin n → E := fun x i ↦ x (u (σ i))
  let g : (ℕ → E) → Fin n → E := fun x i ↦ x (u i)
  have hf_meas : Measurable f :=
    measurable_pi_lambda _ fun i ↦ measurable_pi_apply (u (σ i))
  have hg_meas : Measurable g :=
    measurable_pi_lambda _ fun i ↦ measurable_pi_apply (u i)
  -- The pushforward measure is the law of the sample map.
  have hLaw :
      IdentDistrib (Function.swap X) (id : (ℕ → E) → ℕ → E) μ (μ.map (Function.swap X)) := by
    exact ⟨hX.aemeasurable_swap, aemeasurable_id, Measure.map_id.symm⟩
  -- Precomposition with the sample map recovers the finite tuples of the original family.
  have hfg : IdentDistrib (f ∘ Function.swap X) (g ∘ Function.swap X) μ μ :=
    hX.identDistrib_comp_perm u σ
  have hf_pull : IdentDistrib (f ∘ Function.swap X) f μ (μ.map (Function.swap X)) :=
    hLaw.comp hf_meas
  have hg_pull : IdentDistrib (g ∘ Function.swap X) g μ (μ.map (Function.swap X)) :=
    hLaw.comp hg_meas
  exact (hf_pull.symm.trans hfg).trans hg_pull

/-- Under a finite measure, the full law of a countably indexed exchangeable family is unchanged
by injective reindexing into the same index type. -/
theorem identDistrib_swap_reindex [Countable I] [IsFiniteMeasure μ]
    (hX : IsExchangeable X μ) (σ : I ↪ I) :
    IdentDistrib (Function.swap X) (fun ω i ↦ X (σ i) ω) μ μ := by
  classical
  apply (identDistrib_iff_forall_finset_identDistrib
    hX.aemeasurable_swap (hX.comp_embedding σ).aemeasurable_swap).2
  intro s
  let e := (Fintype.equivFin s).symm
  let u : Fin (Fintype.card s) ↪ I :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let es : (Fin (Fintype.card s) → E) ≃ᵐ (s → E) :=
    MeasurableEquiv.piCongrLeft (fun _ : s ↦ E) e
  have htuple := (isExchangeable_iff_identDistrib_of_pairwise_distinct X μ).mp hX _ u
    (u.trans σ)
  have htransport (Y : I → Ω → E) :
      es ∘ (fun ω i ↦ Y (u i) ω) = fun ω ↦ s.restrict (Function.swap Y ω) := by
    funext ω j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : s ↦ E) e (fun k ↦ Y (u k) ω) i
  rw [← htransport X, ← htransport (fun i ↦ X (σ i))]
  exact htuple.comp es.measurable

/-- Permuting any finite prefix of an exchangeable sequence preserves its full sequence law
under a finite measure. -/
theorem identDistrib_permutePrefix {X : ℕ → Ω → E} [IsFiniteMeasure μ]
    (hX : IsExchangeable X μ) (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    IdentDistrib (Function.swap X) (permutePrefix n ρ ∘ Function.swap X) μ μ :=
  hX.identDistrib_swap_reindex (ρ.extendDomain Fin.equivSubtype).toEmbedding

end IsExchangeable

section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → E}

/-- Under a finite measure, exchangeability is equivalent to full-law invariance under all
injective reindexings. Finite permutations extend to permutations of the whole sequence. -/
theorem isExchangeable_iff_identDistrib_injective_reindex :
    IsExchangeable X μ ↔ ∀ N : ℕ ↪ ℕ,
      IdentDistrib (Function.swap X) (Function.swap (X ∘ N)) μ μ := by
  constructor
  · exact fun h N => h.identDistrib_swap_reindex N
  · intro h n u σ
    classical
    let π := σ.viaFintypeEmbedding u
    have htuple := (h π.toEmbedding).symm.comp
      (measurable_pi_lambda (fun z : ℕ → E => fun i : Fin n => z (u i))
        (fun i => measurable_pi_apply (u i)))
    simpa [π, Function.comp_def, Function.swap] using htuple

/-- Every strictly increasing subsequence of an exchangeable sequence has the original law. -/
theorem IsExchangeable.identDistrib_strictMono_subsequence
    (h : IsExchangeable X μ) {N : ℕ → ℕ} (hN : StrictMono N) :
    IdentDistrib (Function.swap X) (Function.swap (X ∘ N)) μ μ :=
  h.identDistrib_swap_reindex ⟨N, hN.injective⟩

end
