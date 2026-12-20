/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral bounds for functions of independent pairs

For independent random variables, consider a nonnegative function of the pair.
Suppose its sections are almost everywhere integrable under the second marginal
law, and their integrals are bounded almost everywhere by a function integrable
under the first marginal law. The function of the pair is then integrable, and
its expectation is bounded by the integral of that upper bound.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.IndepFun

universe v w x

variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- A nonnegative function of an independent pair is integrable if its sections are
integrable under the second marginal law and their integrals have an integrable upper
bound under the first marginal law. Integrating that bound controls its expectation. -/
theorem integrable_comp_pair_and_integral_le
    {A : Type w} {D : Type x} [MeasurableSpace A] [MeasurableSpace D]
    (X : Ω → A) (Y : Ω → D) (φ : A × D → ℝ) (C : A → ℝ)
    (h_independent : ProbabilityTheory.IndepFun X Y ℙ)
    (hX : AEMeasurable X ℙ) (hY : AEMeasurable Y ℙ)
    (hφ : AEMeasurable φ ((ℙ.map X).prod (ℙ.map Y)))
    (hφ_nonnegative : ∀ z, 0 ≤ φ z)
    (hsection : ∀ᵐ a ∂ℙ.map X, Integrable (fun d ↦ φ (a, d)) (ℙ.map Y))
    (hC : Integrable C (ℙ.map X))
    (hbound : ∀ᵐ a ∂ℙ.map X, (∫ d, φ (a, d) ∂ℙ.map Y) ≤ C a) :
    Integrable (fun ω ↦ φ (X ω, Y ω)) ℙ ∧
      (∫ ω, φ (X ω, Y ω) ∂ℙ) ≤ ∫ a, C a ∂ℙ.map X := by
  have hφStrong := hφ.aestronglyMeasurable
  have hinnerMeasurable : AEStronglyMeasurable
      (fun a ↦ ∫ d, ‖φ (a, d)‖ ∂ℙ.map Y) (ℙ.map X) :=
    hφStrong.norm.integral_prod_right'
  have hinnerIntegrable : Integrable
      (fun a ↦ ∫ d, ‖φ (a, d)‖ ∂ℙ.map Y) (ℙ.map X) := by
    apply Integrable.mono' hC hinnerMeasurable
    exact hbound.mono fun a ha ↦ by
      have hinnerNonnegative : 0 ≤ ∫ d, ‖φ (a, d)‖ ∂ℙ.map Y :=
        integral_nonneg fun d ↦ norm_nonneg _
      have hnormIntegral :
          (∫ d, ‖φ (a, d)‖ ∂ℙ.map Y) = ∫ d, φ (a, d) ∂ℙ.map Y := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun d ↦ by
          simp only [Real.norm_eq_abs, abs_of_nonneg (hφ_nonnegative (a, d))]
      rw [Real.norm_eq_abs, abs_of_nonneg hinnerNonnegative, hnormIntegral]
      exact ha
  have hprod : Integrable φ ((ℙ.map X).prod (ℙ.map Y)) := by
    exact (integrable_prod_iff hφStrong).2
      ⟨hsection, hinnerIntegrable⟩
  have hpairMeasurable : AEMeasurable (fun ω ↦ (X ω, Y ω)) ℙ := hX.prodMk hY
  have hmap :
      ℙ.map (fun ω ↦ (X ω, Y ω)) = (ℙ.map X).prod (ℙ.map Y) :=
    h_independent.map_prod_eq_prod_map_map hX hY
  have hφMap : AEStronglyMeasurable φ (ℙ.map fun ω ↦ (X ω, Y ω)) := by
    rw [hmap]
    exact hφStrong
  have hprodMap : Integrable φ (ℙ.map fun ω ↦ (X ω, Y ω)) := by
    rw [hmap]
    exact hprod
  have hcomp : Integrable (fun ω ↦ φ (X ω, Y ω)) ℙ :=
    (integrable_map_measure hφMap hpairMeasurable).1 hprodMap
  refine ⟨hcomp, ?_⟩
  calc
    (∫ ω, φ (X ω, Y ω) ∂ℙ) =
        ∫ z, φ z ∂ℙ.map (fun ω ↦ (X ω, Y ω)) := by
      exact (integral_map hpairMeasurable hφMap).symm
    _ = ∫ z, φ z ∂(ℙ.map X).prod (ℙ.map Y) := by rw [hmap]
    _ = ∫ a, ∫ d, φ (a, d) ∂ℙ.map Y ∂ℙ.map X := integral_prod φ hprod
    _ ≤ ∫ a, C a ∂ℙ.map X :=
      integral_mono_ae hprod.integral_prod_left hC
        hbound

end ProbabilityTheory.IndepFun

end
