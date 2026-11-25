module

public import ReasLib.Probability.Exchangeability
public import ReasLib.Analysis.FunctionSymmetry.CoordinatePermutation
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Fintype.EquivFin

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
under a probability measure. -/
theorem identDistrib_permutePrefix {X : ℕ → Ω → E} [IsProbabilityMeasure μ]
    (hX : IsExchangeable X μ) (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    IdentDistrib (Function.swap X) (permutePrefix n ρ ∘ Function.swap X) μ μ :=
  hX.identDistrib_swap_reindex (ρ.extendDomain Fin.equivSubtype).toEmbedding

end IsExchangeable
