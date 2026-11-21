module

public import Mathlib.Probability.Process.Predictable
public import ReasLib.MeasureTheory.MeasurableSpace.FactorsThrough

public section

open MeasureTheory
open scoped MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The first `n` outcomes of a coin-toss process, viewed as a history indexed by `Fin n`. -/
@[expose] def coinTossHistory (D : ℕ → Ω → Bool) (n : ℕ) : Ω → Fin n → Bool :=
  fun ω i ↦ D i.val ω

variable {D : ℕ → Ω → Bool}

private lemma coinTossHistory_prefix_factorsThrough {m n : ℕ} (hmn : m ≤ n) :
    (coinTossHistory D m).FactorsThrough (coinTossHistory D n) := by
  intro ω ω' hω
  funext i
  exact congr_fun hω ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩

variable [mΩ : MeasurableSpace Ω]

/-- The length-`n` coin-toss history is measurable whenever each single toss is measurable. -/
theorem measurable_coinTossHistory (hD : ∀ n, Measurable (D n)) (n : ℕ) :
    Measurable (coinTossHistory D n) :=
  measurable_pi_lambda (coinTossHistory D n) fun i ↦ hD i.val

/-- The natural filtration of the finite-history process
`ω ↦ (D₀(ω), ..., D_{n-1}(ω))` for a sequence of measurable coin tosses. -/
@[expose] def coinTossFiltration (hD : ∀ n, Measurable (D n)) : Filtration ℕ mΩ :=
  Filtration.natural (coinTossHistory D) fun n ↦ (measurable_coinTossHistory hD n).stronglyMeasurable

/-- The time-`n` σ-algebra of the coin-toss filtration is the pullback along the
length-`n` history map. -/
theorem coinTossFiltration_apply (hD : ∀ n, Measurable (D n)) (n : ℕ) :
    coinTossFiltration hD n = MeasurableSpace.comap (coinTossHistory D n) inferInstance := by
  change (⨆ m ≤ n, MeasurableSpace.comap (coinTossHistory D m) inferInstance) =
    MeasurableSpace.comap (coinTossHistory D n) inferInstance
  apply le_antisymm
  · refine iSup₂_le fun m hmn ↦ ?_
    exact (Measurable.iff_factorsThrough_of_finite.mpr
      (coinTossHistory_prefix_factorsThrough (D := D) hmn)).comap_le
  · exact le_iSup_of_le n <| le_iSup_of_le le_rfl le_rfl

/-- A natural-number-valued process is strongly predictable for the filtration of measurable
coin tosses exactly when its initial value factors through the empty history and its value at
time `n + 1` depends only on the first `n` tosses. -/
theorem isStronglyPredictable_coinTossFiltration_iff (hD : ∀ n, Measurable (D n))
    {H : ℕ → Ω → ℕ} :
    IsStronglyPredictable (coinTossFiltration hD) H ↔
      (H 0).FactorsThrough (coinTossHistory D 0) ∧
        ∀ n, (H (n + 1)).FactorsThrough (coinTossHistory D n) := by
  have slice (n : ℕ) (g : Ω → ℕ) :
      StronglyMeasurable[coinTossFiltration hD n] g ↔
        g.FactorsThrough (coinTossHistory D n) := by
    rw [coinTossFiltration_apply]
    exact stronglyMeasurable_iff_measurable.trans Measurable.iff_factorsThrough_of_finite
  rw [IsStronglyPredictable.iff_measurable_add_one]
  exact and_congr (slice 0 (H 0)) (forall_congr' fun n ↦ slice n (H (n + 1)))

end ProbabilityTheory
