/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import ReasLib.Probability.Independence.EventClasses

/-!
# Independence tested on closed lower orthants

A measurable family of real random variables is independent if and only if
the probability of every finite simultaneous system of lower bounds of the form
`X j ≤ x j` factors as the product of the corresponding marginal probabilities.
The criterion uses that closed lower rays generate the Borel sigma-algebra
on the real line.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open Set MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]

/-- If the measure of every finite closed lower-orthant preimage factors into the marginal
preimage measures, then the event classes of closed lower-interval preimages are independent. -/
private lemma iic_preimage_family_iIndepSets (μ : Measure Ω) (X : ι → Ω → ℝ)
    (h :
      ∀ (J : Finset ι) (x : J → ℝ),
        μ (⋂ j : J, X j ⁻¹' Iic (x j)) = ∏ j : J, μ (X j ⁻¹' Iic (x j))) :
    iIndepSets (fun i ↦ Set.preimage (X i) '' (range Iic : Set (Set ℝ))) μ := by
  rw [iIndepSets_iff]
  intro J s hs
  classical
  -- Each selected event comes from a closed lower interval, giving one threshold per index.
  have hx : ∀ j : J, ∃ a : ℝ, s j.1 = X j.1 ⁻¹' Iic a := by
    intro j
    rcases hs j.1 j.2 with ⟨t, ⟨a, rfl⟩, ht⟩
    exact ⟨a, ht.symm⟩
  choose x hx using hx
  have hs_eq : (fun j : J ↦ s j.1) = fun j : J ↦ X j.1 ⁻¹' Iic (x j) :=
    funext hx
  rw [← Set.iInter_subtype (· ∈ J) (fun j : J ↦ s j.1),
    ← Finset.prod_coe_sort J (fun i ↦ μ (s i))]
  calc
    μ (⋂ j : J, s j.1) = μ (⋂ j : J, X j.1 ⁻¹' Iic (x j)) :=
      congrArg (fun f : J → Set Ω ↦ μ (⋂ j, f j)) hs_eq
    _ = ∏ j : J, μ (X j.1 ⁻¹' Iic (x j)) := h J x
    _ = ∏ j : J, μ (s j.1) :=
      congrArg (fun f : J → Set Ω ↦ ∏ j, μ (f j)) hs_eq.symm

/-- A measurable real-valued family is independent under `μ` if and only if, for every finite
set of indices and every choice of real thresholds, the measure of the closed lower-orthant
preimage is the product of the marginal closed lower-interval preimage measures. -/
theorem iIndepFun_iff_measure_iInter_preimage_Iic_eq_prod (μ : Measure Ω := by volume_tac)
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    iIndepFun X μ ↔
      ∀ (J : Finset ι) (x : J → ℝ),
        μ (⋂ j : J, X j ⁻¹' Iic (x j)) = ∏ j : J, μ (X j ⁻¹' Iic (x j)) := by
  constructor
  · intro h J x
    classical
    let A : ι → Set ℝ := fun i ↦ if hi : i ∈ J then Iic (x ⟨i, hi⟩) else univ
    have hA : ∀ i, i ∈ J → MeasurableSet (A i) := by
      intro i hi
      simpa only [A, dite_eq_left hi] using measurableSet_Iic (a := x ⟨i, hi⟩)
    -- Specialize the measurable-set factorization to the selected closed lower intervals.
    have h_main := h.measure_inter_preimage_eq_mul J hA
    rw [← Set.iInter_subtype (· ∈ J) (fun j : J ↦ X j.1 ⁻¹' A j.1),
      ← Finset.prod_coe_sort J (fun i ↦ μ (X i ⁻¹' A i))] at h_main
    have h_restrict : (fun j : J ↦ X j.1 ⁻¹' A j.1) =
        fun j : J ↦ X j.1 ⁻¹' Iic (x j) := by
      funext j
      simp only [A, dite_eq_left j.2]
    exact (congrArg (fun f : J → Set Ω ↦ μ (⋂ j, f j) = ∏ j, μ (f j)) h_restrict).mp h_main
  · intro h
    -- The real closed lower intervals form a π-system generating the Borel σ-algebra.
    exact iIndepFun_of_iIndepSets_preimage_generators μ X hX
      (fun _ : ι ↦ (range Iic : Set (Set ℝ)))
      (fun _ ↦ isPiSystem_Iic)
      (fun _ ↦ (borel_eq_generateFrom_Iic ℝ).symm)
      (iic_preimage_family_iIndepSets μ X h)

end ProbabilityTheory
