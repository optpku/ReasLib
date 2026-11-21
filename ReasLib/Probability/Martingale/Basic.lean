module

public import Mathlib.Probability.Martingale.Basic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace MeasureTheory.Submartingale

universe u v

variable {ι : Type u} {Ω : Type v} [Preorder ι]
variable {m0 : MeasurableSpace Ω}
variable {ℱ : Filtration ι m0} {μ : Measure Ω}

/-- On a finite measure space, the pointwise positive part of a real-valued submartingale
`X` shifted by a real constant `a`, given by `max (X i ω - a) 0`, is a submartingale
for the same filtration and measure. -/
public theorem pos_sub_const {X : ι → Ω → ℝ} [IsFiniteMeasure μ]
    (hX : Submartingale X ℱ μ) (a : ℝ) :
    Submartingale ((X - fun _ _ ↦ a)⁺) ℱ μ := by
  simpa using (hX.sub_martingale (martingale_const ℱ μ a)).pos

end MeasureTheory.Submartingale

namespace MeasureTheory

open scoped MeasureTheory

universe u v

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ℱ : Filtration ℤ m0} {f : ℤ → Ω → E}

/-- A strongly adapted, integrable process indexed by `ℤ` on a finite measure space is a
martingale if its current value almost everywhere equals the conditional expectation of its next
value given the current filtration level. -/
public theorem Martingale.of_int_succ (hadp : StronglyAdapted ℱ f) (hint : ∀ i, Integrable (f i) μ)
    (hf : ∀ i, f i =ᵐ[μ] μ[f (i + 1) | ℱ i]) :
    Martingale f ℱ μ := by
  refine ⟨hadp, fun i j hij ↦ ?_⟩
  induction j, hij using Int.leInduction with
  | base =>
      refine ae_of_all _ fun _ ↦ ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)]
  | succ k hik hk =>
      filter_upwards [hk, condExp_congr_ae (hf k), ℱ.condExp_condExp (f (k + 1)) hik]
        with ω hω₁ hω₂ hω₃
      rw [← hω₁, hω₂, hω₃]

variable [PartialOrder E] [IsOrderedAddMonoid E] [ClosedIciTopology E] [IsOrderedModule ℝ E]

/-- A strongly adapted, integrable process indexed by `ℤ` on a finite measure space is a
submartingale if its current value is almost everywhere at most the conditional expectation of
its next value given the current filtration level. -/
public theorem Submartingale.of_int_succ (hadp : StronglyAdapted ℱ f) (hint : ∀ i, Integrable (f i) μ)
    (hf : ∀ i, f i ≤ᵐ[μ] μ[f (i + 1) | ℱ i]) :
    Submartingale f ℱ μ := by
  refine ⟨hadp, fun i j hij ↦ ?_, hint⟩
  induction j, hij using Int.leInduction with
  | base =>
      refine ae_of_all _ fun _ ↦ ?_
      rw [condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i)]
  | succ k hik hk =>
      filter_upwards [hk, condExp_mono (hint k) integrable_condExp (hf k),
        ℱ.condExp_condExp (f (k + 1)) hik] with ω hω₁ hω₂ hω₃
      grw [hω₁, hω₂, hω₃]

/-- A strongly adapted, integrable process indexed by `ℤ` on a finite measure space is a
supermartingale if the conditional expectation of its next value given the current filtration
level is almost everywhere at most its current value. -/
public theorem Supermartingale.of_int_succ (hadp : StronglyAdapted ℱ f) (hint : ∀ i, Integrable (f i) μ)
    (hf : ∀ i, μ[f (i + 1) | ℱ i] ≤ᵐ[μ] f i) :
    Supermartingale f ℱ μ := by
  rw [← neg_neg f]
  refine (Submartingale.of_int_succ hadp.neg (fun i ↦ (hint i).neg) fun i ↦
    Filter.EventuallyLE.trans ?_ (condExp_neg ..).symm.le).neg
  filter_upwards [hf i] with x hx using neg_le_neg hx

end MeasureTheory
