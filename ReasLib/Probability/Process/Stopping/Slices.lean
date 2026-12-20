/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Stopping
public import ReasLib.Probability.Process.FuturePath

/-!
# Stopping-time slices and future paths

On the event that the stopping time equals a finite time `s`, the stopped value
is `X s` and the future path at offset `t` is `X (s + t)`. For commutative
time addition, this path agrees with the ordinary future path from `s`.

For countable partially ordered time, a coordinatewise measurable process has
a measurable stopped value, including the default evaluation at infinity.
With additive time, applying this result at each offset gives measurability of
the future path after the stopping time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory

namespace MeasureTheory

variable {I Ω E : Type*} [MeasurableSpace E]

/-- On a countable partially ordered time set, the stopped value of a coordinatewise
measurable process is ambient-measurable, including its default evaluation at infinity. -/
theorem measurable_stoppedValue_of_countable [PartialOrder I] [Countable I] [Nonempty I]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration I mΩ}
    {X : I → Ω → E} (hX : ∀ t, Measurable[mΩ] (X t))
    {τ : Ω → WithTop I} (hτ : IsStoppingTime ℱ τ) :
    Measurable[mΩ] (stoppedValue X τ) := by
  have hfinite (i : I) : MeasurableSet[mΩ] {ω | τ ω = (i : WithTop I)} :=
    ℱ.le i _ (hτ.measurableSet_eq_of_countable i)
  have htop : MeasurableSet[mΩ] {ω | τ ω = ⊤} := by
    have hcompl : {ω | τ ω = ⊤} = (⋃ i : I, {ω | τ ω = (i : WithTop I)})ᶜ := by
      ext ω
      cases hω : τ ω with
      | top => simp [hω]
      | coe i => simp [hω]
    rw [hcompl]
    exact (MeasurableSet.iUnion hfinite).compl
  intro A hA
  have hpreimage : stoppedValue X τ ⁻¹' A =
      ⋃ i : WithTop I, {ω | τ ω = i} ∩ X i.untopA ⁻¹' A := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      stoppedValue]
    exact ⟨fun hω ↦ ⟨τ ω, rfl, hω⟩, fun ⟨_, hi, hω⟩ ↦ hi.symm ▸ hω⟩
  rw [hpreimage]
  refine MeasurableSet.iUnion fun i ↦ ?_
  refine MeasurableSet.inter ?_ (hX i.untopA hA)
  cases i with
  | top => exact htop
  | coe i => exact hfinite i

end MeasureTheory

namespace ProbabilityTheory

variable {I Ω E : Type*}

/-- On the fiber `τ ω = s` of a finite time `s`, the stopped future path evaluates at
offset `t` as the process at time `s + t`. -/
theorem futurePathAfterStoppingTime_eq_shift [AddMonoid I]
    (X : I → Ω → E) (τ : Ω → WithTop I) {s : I} {ω : Ω}
    (hτω : τ ω = (s : WithTop I)) :
    futurePathAfterStoppingTime X τ ω = fun t ↦ X (s + t) ω := by
  funext t
  have hne : τ ω ≠ ⊤ := hτω.trans_ne WithTop.coe_ne_top
  have htime : (τ ω).untop hne = s := by
    apply WithTop.coe_injective
    rw [WithTop.coe_untop, hτω]
  rw [futurePathAfterStoppingTime_apply_of_ne_top X τ ω t hne, htime]

/-- On a finite time fiber `τ ω = s`, the stopped value is the process value `X s ω`. -/
theorem stoppedValue_eq_on_timeSlice [Nonempty I]
    (X : I → Ω → E) (τ : Ω → WithTop I) {s : I} {ω : Ω}
    (hτω : τ ω = (s : WithTop I)) :
    stoppedValue X τ ω = X s ω := by
  simp [stoppedValue, hτω]

/-- For commutative time addition, the stopped future path on a finite time fiber is the
deterministic future path at that time. -/
theorem futurePathAfterStoppingTime_eq_futurePath [AddCommMonoid I]
    (X : I → Ω → E) (τ : Ω → WithTop I) {s : I} {ω : Ω}
    (hτω : τ ω = (s : WithTop I)) :
    futurePathAfterStoppingTime X τ ω = futurePath X s ω := by
  rw [futurePathAfterStoppingTime_eq_shift X τ hτω]
  funext t
  change X (s + t) ω = X (t + s) ω
  rw [add_comm s t]

/-- For countable partially ordered additive time, the future path after a stopping time
is measurable whenever each process coordinate is measurable. -/
theorem measurable_futurePathAfterStoppingTime
    [PartialOrder I] [AddMonoid I] [Countable I] [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {ℱ : Filtration I mΩ} {X : I → Ω → E} (hX : ∀ t, Measurable (X t))
    {τ : Ω → WithTop I} (hτ : IsStoppingTime ℱ τ) :
    Measurable (futurePathAfterStoppingTime X τ) := by
  refine Measurable.of_eval fun t ↦ ?_
  exact measurable_stoppedValue_of_countable (X := fun s ↦ X (s + t)) (fun s ↦ hX (s + t)) hτ

end ProbabilityTheory
