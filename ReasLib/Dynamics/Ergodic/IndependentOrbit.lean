/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import ReasLib.MeasureTheory.MeasurableSpace.OrbitTail
public import ReasLib.Probability.Independence.IID

import Mathlib.Probability.Independence.ZeroOne

/-!
# Ergodicity from independent orbit coordinates

Suppose the measurable coordinates obtained by iterating a self-map and then
applying a fixed observable generate the ambient σ-algebra. If these coordinates
are independent, every strictly invariant measurable event is a tail event and
has probability zero or one by Kolmogorov's zero-one law. This gives
pre-ergodicity. The module also gives the i.i.d. specialization and its ergodicity
conclusion under measure preservation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory

universe u v

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {E : Type v} [mE : MeasurableSpace E]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {τ : Ω → Ω} {X : ℕ → Ω → E}

namespace ProbabilityTheory

/-- A self-map is pre-ergodic under a probability measure if its measurable, independent
orbit coordinates `X n = X 0 ∘ τ^[n]` generate a `σ`-algebra containing the ambient one.
Strictly invariant measurable sets are tail events, so Kolmogorov's zero-one law makes
them almost empty or almost full. -/
theorem preErgodic_of_iIndepFun_of_iterate_eq
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : iIndepFun X P)
    (h_generate : mΩ ≤ ⨆ n : ℕ, MeasurableSpace.comap (X n) mE)
    (hX_iterate : ∀ n : ℕ, X n = X 0 ∘ τ^[n]) :
    PreErgodic τ P := by
  let ℱ : ℕ → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap (X n) mE
  refine ⟨?_⟩
  intro A hA hA_invariant
  -- First identify invariant events as tail events.
  have hA_tail :
      MeasurableSet[tailRandomVariableMeasurableSpace X] A :=
    MeasurableSpace.invariants_le_tail_of_iterate_eq h_generate hX_iterate A <|
      MeasurableSpace.measurableSet_invariants.mpr ⟨hA, hA_invariant⟩
  have h_tail_eq : tailRandomVariableMeasurableSpace X = limsup ℱ atTop := by
    change limsup ℱ cofinite = limsup ℱ atTop
    rw [Nat.cofinite_eq_atTop]
  have hA_limsup : MeasurableSet[limsup ℱ atTop] A := by
    rw [← h_tail_eq]
    exact hA_tail
  -- Kolmogorov's `0`-`1` law makes every tail event almost empty or almost full.
  have hPA : P A = 0 ∨ P A = 1 :=
    measure_zero_or_one_of_measurableSet_limsup_atTop
      (fun n ↦ (hX_meas n).comap_le) hX_indep.iIndep hA_limsup
  rcases hPA with hPA | hPA
  · exact eventuallyConst_set'.2 <| Or.inl <| ae_eq_empty.2 hPA
  · have hA_compl : P Aᶜ = 0 := by
      rw [measure_compl hA (measure_ne_top P A), IsProbabilityMeasure.measure_univ, hPA, tsub_self]
    exact eventuallyConst_set'.2 <| Or.inr <| ae_eq_univ.2 hA_compl

/-- Measurable i.i.d. orbit coordinates `X n = X 0 ∘ τ^[n]` give pre-ergodicity of `τ` if
their coordinate `σ`-algebra contains the ambient `σ`-algebra of the probability space. -/
theorem preErgodic_of_iid_of_iterate_eq
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_iid : IsIID X P)
    (h_generate : mΩ ≤ ⨆ n : ℕ, MeasurableSpace.comap (X n) mE)
    (hX_iterate : ∀ n : ℕ, X n = X 0 ∘ τ^[n]) :
    PreErgodic τ P :=
  preErgodic_of_iIndepFun_of_iterate_eq hX_meas hX_iid.iIndepFun h_generate hX_iterate

end ProbabilityTheory

namespace MeasureTheory.MeasurePreserving

/-- A probability-measure-preserving map `τ` is ergodic if its measurable i.i.d. orbit
coordinates `X n = X 0 ∘ τ^[n]` generate a `σ`-algebra containing the ambient one.
The zero-one law for strictly invariant sets supplies pre-ergodicity, which combines
with measure preservation to give ergodicity. -/
theorem ergodic_of_iid_of_iterate_eq
    (hτ : MeasurePreserving τ P P)
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_iid : IsIID X P)
    (h_generate : mΩ ≤ ⨆ n : ℕ, MeasurableSpace.comap (X n) mE)
    (hX_iterate : ∀ n : ℕ, X n = X 0 ∘ τ^[n]) :
    Ergodic τ P :=
  ⟨hτ, preErgodic_of_iid_of_iterate_eq hX_meas hX_iid h_generate hX_iterate⟩

end MeasureTheory.MeasurePreserving
