/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Beta
public import ReasLib.Probability.Independence.ConditionalBernoulli

import Mathlib.Data.Fin.Embedding
import ReasLib.Probability.Moments.Determinacy

/-!
# The beta directing law for a Pólya urn

For a conditionally i.i.d. Bernoulli sequence, the probability of an
all-black prefix of length `n` is the `n`th moment of its directing
parameter. The Pólya-urn prefix probabilities give the moments of a
beta law, which determine the directing law because it is supported
on the unit interval. For an urn with positive initial counts of both
colors, the two shape parameters are those initial counts.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory unitInterval
open scoped BigOperators

namespace ProbabilityTheory.PolyaUrn

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- If a conditionally i.i.d. Bernoulli sequence has all-black prefix probabilities given by
the products of `(a + k) / (a + b + k)` for positive shapes `a` and `b`, its directing
parameter has Beta law with those shapes. -/
theorem hasLaw_beta_of_black_prefix
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    {Z : Ω → unitInterval} (hX : IsConditionallyBernoulliIID Z X μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h_black_prefix : ∀ n : ℕ,
      (μ {ω | ∀ i : Fin n, X i ω = true}).toReal =
        ∏ k ∈ Finset.range n, (a + k) / (a + b + k)) :
    HasLaw (fun ω ↦ (Z ω : ℝ)) (betaMeasure a b) μ := by
  have hBounded : Bornology.IsBounded (Set.range fun ω ↦ (Z ω : ℝ)) := by
    refine (Metric.isBounded_Icc (a := (0 : ℝ)) (b := 1)).subset ?_
    rintro _ ⟨ω, rfl⟩
    exact (Z ω).property
  -- Integrating the conditional all-black probability gives the same moments as the Beta law.
  have hMoments : ∀ n : ℕ,
      moment (fun ω ↦ (Z ω : ℝ)) n μ = moment (id : ℝ → ℝ) n (betaMeasure a b) := by
    intro n
    change (∫ ω, (Z ω : ℝ) ^ n ∂μ) = ∫ x, x ^ n ∂betaMeasure a b
    calc
      _ = (μ {ω | ∀ i : Fin n, X i ω = true}).toReal :=
        hX.integral_pow_eq_measure_all_true Fin.valEmbedding
      _ = ∏ k ∈ Finset.range n, (a + k) / (a + b + k) := h_black_prefix n
      _ = _ := (integral_pow_betaMeasure_eq_prod a b ha hb n).symm
  have hIdent :=
    @identDistrib_of_forall_moment_eq_of_isBounded_range Ω ℝ _ _ μ (betaMeasure a b)
      _ (isProbabilityMeasureBeta ha hb) _ (id : ℝ → ℝ)
      (measurable_subtype_coe.comp hX.measurable) measurable_id hBounded
      (integrable_abs_pow_betaMeasure ha hb) hMoments
  exact hIdent.symm.hasLaw HasLaw.id

/-- For Pólya-urn prefix probabilities with `M` initial black balls out of `N` and
`0 < M < N`, the directing parameter of a conditionally i.i.d. Bernoulli sequence
has Beta law with shapes `M` and `N - M`. -/
theorem hasLaw_beta_of_black_prefix_nat
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool}
    {Z : Ω → unitInterval} (hX : IsConditionallyBernoulliIID Z X μ)
    {M N : ℕ} (hM : 0 < M) (hMN : M < N)
    (h_black_prefix : ∀ n : ℕ,
      (μ {ω | ∀ i : Fin n, X i ω = true}).toReal =
        ∏ k ∈ Finset.range n, ((M + k : ℕ) : ℝ) / ((N + k : ℕ) : ℝ)) :
    HasLaw (fun ω ↦ (Z ω : ℝ)) (betaMeasure M (N - M : ℕ)) μ := by
  have hM_real : 0 < (M : ℝ) := by exact_mod_cast hM
  have hNM_real : 0 < ((N - M : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hMN
  have hSum : (M : ℝ) + ((N - M : ℕ) : ℝ) = N := by
    rw [add_comm]
    exact_mod_cast Nat.sub_add_cancel hMN.le
  refine hasLaw_beta_of_black_prefix hX hM_real hNM_real fun n ↦ ?_
  simpa only [Nat.cast_add, hSum] using h_black_prefix n

end ProbabilityTheory.PolyaUrn
