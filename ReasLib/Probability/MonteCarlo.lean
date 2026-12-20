/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.StrongLaw

/-!
# Almost sure convergence of Monte Carlo averages

For pairwise independent samples with a common law, the strong law gives
almost sure convergence of the sample average of any integrable real
observable to its integral under that law. For independent uniform samples
on `[0, 1]`, this specializes to almost sure convergence of the Monte Carlo
average to the Lebesgue integral over the unit interval.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 5.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ProbabilityTheory

universe u v

/-- For pairwise independent samples with common law `μ` under `P`, the sample averages
of a real observable integrable under `μ` converge `P`-almost surely to its integral against `μ`. -/
theorem tendsto_sample_average_of_hasLaw_ae
    {Ω : Type u} [MeasurableSpace Ω] {S : Type v} [MeasurableSpace S]
    (P : Measure Ω) (μ : Measure S) {f : S → ℝ} (X : ℕ → Ω → S)
    (hX_indep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hX_law : ∀ n, HasLaw (X n) μ P) (hf : Integrable f μ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (X i ω)) / n) atTop
        (𝓝 (∫ x, f x ∂μ)) := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ f (X n ω)
  have hf_law : HasLaw f (Measure.map f μ) μ :=
    ⟨hf.aestronglyMeasurable.aemeasurable, rfl⟩
  have hY_law (n : ℕ) : HasLaw (Y n) (Measure.map f μ) P :=
    hf_law.fun_comp (hX_law n)
  have hY_integrable : Integrable (Y 0) P := by
    have hf_map : Integrable f (Measure.map (X 0) P) := by
      simpa [(hX_law 0).map_eq] using hf
    exact hf_map.comp_aemeasurable (hX_law 0).aemeasurable
  have hY_pairwise : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j := by
    intro i j hij
    change (f ∘ X i) ⟂ᵢ[P] (f ∘ X j)
    refine (hX_indep hij).comp₀ (hX_law i).aemeasurable (hX_law j).aemeasurable ?_ ?_
    · rw [(hX_law i).map_eq]
      exact hf_law.aemeasurable
    · rw [(hX_law j).map_eq]
      exact hf_law.aemeasurable
  have hY_ident (n : ℕ) : IdentDistrib (Y n) (Y 0) P P :=
    (hY_law n).identDistrib (hY_law 0)
  have hY_expectation : P[Y 0] = ∫ x, f x ∂μ :=
    (hX_law 0).integral_comp hf.aestronglyMeasurable
  simpa [hY_expectation, Y] using
    strong_law_ae_real Y hY_integrable hY_pairwise hY_ident

/-- For mutually independent samples `X₁, X₂, …` uniformly distributed on `[0,1]`,
the Monte Carlo averages of a real function integrable on `[0,1]` converge almost surely
to its integral against Lebesgue measure restricted to `[0,1]`. -/
theorem tendsto_monteCarlo_unitInterval_ae
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℝ → ℝ} (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P)
    (hX_law : ∀ n, HasLaw (X (n + 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) P)
    (hf : Integrable f (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (X (i + 1) ω)) / n) atTop
        (𝓝 (∫ x, f x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))) :=
  tendsto_sample_average_of_hasLaw_ae P _ (fun n ↦ X (n + 1))
    (fun _ _ hij ↦ hX_indep.indepFun hij) hX_law hf

end ProbabilityTheory
