/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import ReasLib.MeasureTheory.MeasurableSpace.OrbitTail
public import ReasLib.Probability.Independence.IID

import Mathlib.Probability.IdentDistribIndep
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

/-- A quasi-measure-preserving self-map is pre-ergodic under a probability measure if its
measurable, independent orbit coordinates `X n = X 0 ∘ τ^[n]` generate a `σ`-algebra containing
the ambient one. Strictly invariant measurable sets are tail events, so Kolmogorov's zero-one
law makes them almost empty or almost full. -/
theorem preErgodic_of_iIndepFun_of_iterate_eq
    (hτ : QuasiMeasurePreserving τ P P)
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : iIndepFun X P)
    (h_generate : mΩ ≤ ⨆ n : ℕ, MeasurableSpace.comap (X n) mE)
    (hX_iterate : ∀ n : ℕ, X n = X 0 ∘ τ^[n]) :
    PreErgodic τ P := by
  let ℱ : ℕ → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap (X n) mE
  refine PreErgodic.of_preimage_eq hτ ?_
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
  · exact eventuallyEmptyOrUniv_iff'.2 <| Or.inl <| ae_eq_empty.2 hPA
  · have hA_compl : P Aᶜ = 0 := by
      rw [measure_compl hA (measure_ne_top P A), IsProbabilityMeasure.measure_univ, hPA, tsub_self]
    exact eventuallyEmptyOrUniv_iff'.2 <| Or.inr <| ae_eq_univ.2 hA_compl

/-- Measurable i.i.d. orbit coordinates `X n = X 0 ∘ τ^[n]` give pre-ergodicity of `τ` if
their coordinate `σ`-algebra contains the ambient `σ`-algebra of the probability space. -/
theorem preErgodic_of_iid_of_iterate_eq
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_iid : IsIID X P)
    (h_generate : mΩ ≤ ⨆ n : ℕ, MeasurableSpace.comap (X n) mE)
    (hX_iterate : ∀ n : ℕ, X n = X 0 ∘ τ^[n]) :
    PreErgodic τ P := by
  let Y : Ω → ℕ → E := fun ω n ↦ X n ω
  have hY : Measurable Y := measurable_pi_iff.mpr hX_meas
  have hY_comap : (inferInstance : MeasurableSpace (ℕ → E)).comap Y = mΩ := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, Y]
    exact le_antisymm (iSup_le fun n ↦ (hX_meas n).comap_le) h_generate
  have h_shift (n : ℕ) : X (n + 1) = X n ∘ τ := by
    rw [hX_iterate (n + 1), hX_iterate n, Function.iterate_succ, Function.comp_assoc]
  have hYτ : Measurable (Y ∘ τ) := measurable_pi_iff.mpr fun n ↦ by
    change Measurable (X n ∘ τ)
    rw [← h_shift n]
    exact hX_meas (n + 1)
  have hτ_meas : Measurable τ := Measurable.of_comap_le <| calc
    mΩ.comap τ = ((inferInstance : MeasurableSpace (ℕ → E)).comap Y).comap τ :=
      congrArg (MeasurableSpace.comap τ) hY_comap.symm
    _ = (inferInstance : MeasurableSpace (ℕ → E)).comap (Y ∘ τ) :=
      MeasurableSpace.comap_comp
    _ ≤ mΩ := hYτ.comap_le
  have h_law : IdentDistrib Y (Y ∘ τ) P P := by
    have h_shifted : iIndepFun (fun n : ℕ ↦ X (n + 1)) P :=
      hX_iid.iIndepFun.precomp (g := Nat.succ) Nat.succ_injective
    refine IdentDistrib.pi (X := X) (Y := fun n : ℕ ↦ X n ∘ τ) ?_ hX_iid.iIndepFun ?_
    · intro n
      rw [← h_shift n]
      exact hX_iid.identDistrib n (n + 1)
    · simpa only [h_shift] using h_shifted
  have h_map : Measure.map Y (Measure.map τ P) = Measure.map Y P := by
    rw [Measure.map_map hY hτ_meas]
    exact h_law.map_eq.symm
  have hτ : MeasurePreserving τ P P := by
    refine ⟨hτ_meas, Measure.ext fun A hA ↦ ?_⟩
    have hA' : MeasurableSet[(inferInstance : MeasurableSpace (ℕ → E)).comap Y] A := by
      rw [hY_comap]
      exact hA
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
    simpa only [Measure.map_apply hY hB] using
      congrArg (fun μ : Measure (ℕ → E) ↦ μ B) h_map
  exact preErgodic_of_iIndepFun_of_iterate_eq hτ.quasiMeasurePreserving
    hX_meas hX_iid.iIndepFun h_generate hX_iterate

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
