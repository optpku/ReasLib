/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.EReal.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Continuity and semicontinuity for extended-real-valued functions

Coercing a continuous real-valued function to `EReal` gives a lower
semicontinuous function. This applies in particular to Lipschitz functions.
Conversely, on a set where an extended-real-valued function takes finite
values, continuity of its real part implies continuity of the original
function there.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 2, for coercion
  and lower semicontinuity.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 10, for the use of
  finite-valued continuity in the relative-interior argument.
-/

@[expose] public section

universe u

namespace Function

section

variable {E : Type u} [TopologicalSpace E]

/-- Continuity of a real-valued function implies lower semicontinuity of its canonical
`EReal` coercion. -/
theorem toEReal_lowerSemicontinuous_of_continuous
    {ω : E → ℝ} (hω : Continuous ω) :
    LowerSemicontinuous ω.toEReal := by
  simpa [Function.toEReal] using
    (continuous_coe_real_ereal.comp hω).lowerSemicontinuous


end

section

variable {E : Type u} [PseudoMetricSpace E]

/-- A Lipschitz real-valued function remains lower semicontinuous after coercion to `EReal`. -/
theorem toEReal_lowerSemicontinuous_of_lipschitz
    {ω : E → ℝ} {L : NNReal} (hω : LipschitzWith L ω) :
    LowerSemicontinuous ω.toEReal :=
  toEReal_lowerSemicontinuous_of_continuous hω.continuous


end

end Function

/-- Lift continuity of `toReal ∘ f` to continuity of `f` on finite-valued sets. -/
lemma continuousOn_ereal_of_toReal {α : Type*} [TopologicalSpace α] {f : α → EReal}
    {s : Set α} (hcont : ContinuousOn (fun x => (f x).toReal) s)
    (hfinite : ∀ x ∈ s, f x ≠ (⊥ : EReal) ∧ f x ≠ (⊤ : EReal)) :
    ContinuousOn f s := by
  have hcont' :
      ContinuousOn (fun x => ((f x).toReal : EReal)) s := by
    exact continuous_coe_real_ereal.comp_continuousOn hcont
  have hEq :
      Set.EqOn (fun x => f x) (fun x => ((f x).toReal : EReal)) s := by
    intro x hx
    have hne_bot : f x ≠ (⊥ : EReal) := (hfinite x hx).1
    have hne_top : f x ≠ (⊤ : EReal) := (hfinite x hx).2
    exact (EReal.coe_toReal hne_top hne_bot).symm
  exact hcont'.congr hEq
