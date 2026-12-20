/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Grouping weighted series by fibers

A map from an index type to a set of keys groups real coefficients into fibers,
with one weight for each fiber. Summability of the weighted terms allows the
sum to be computed by summing the coefficients within each fiber and multiplying
by its weight. Absolute summability also passes to the grouped terms.

Restricting to a subset of keys preserves the weighted sum when every discarded
fiber has coefficient sum zero.
-/

public section

namespace ReasLib

/-- A summably weighted series can be grouped along any
map when the weight is constant on each fiber. -/
lemma summable_norm_tsum_fiber_mul {A B : Type*} (key : A → B) (coeff : A → ℝ)
    (weight : B → ℝ) (hs : Summable fun a ↦ ‖coeff a * weight (key a)‖) :
    Summable fun b ↦ ‖(∑' a : {a // key a = b}, coeff a.val) * weight b‖ := by
  -- Bound each grouped coefficient by the sum of norms on its fiber.
  let grouped := Equiv.sigmaFiberEquiv key
  let terms (a : Σ b, {a // key a = b}) := coeff a.2.val * weight a.1
  have hAbs : Summable fun a ↦ ‖terms a‖ := by
    refine (grouped.summable_iff.mpr hs).congr (fun a ↦ ?_)
    simp only [grouped, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, Function.comp_apply, terms, a.2.property]
  refine hAbs.sigma.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ ?_)
  rw [← tsum_mul_right]
  exact norm_tsum_le_tsum_norm (hAbs.sigma_factor b)

/-- Evaluation after grouping coefficients by their
keys gives the same sum as weighting the original coefficients. -/
lemma tsum_tsum_fiber_mul {A B : Type*} (key : A → B) (coeff : A → ℝ)
    (weight : B → ℝ) (hs : Summable fun a ↦ coeff a * weight (key a)) :
    (∑' b, (∑' a : {a // key a = b}, coeff a.val) * weight b) =
      ∑' a, coeff a * weight (key a) := by
  -- `tsum_fiberwise` regroups the summable evaluation, and the weight is fixed in each fiber.
  refine Eq.trans ?_ (hs.hasSum.tsum_fiberwise key).tsum_eq
  exact tsum_congr fun b ↦ (tsum_mul_right (a := weight b)).symm.trans
    (tsum_congr fun a ↦ congrArg (coeff a.val * ·) (congrArg weight a.property.symm))

/-- If the grouped coefficients outside a set of keys
vanish, the evaluation is unchanged by retaining only terms with keys in that set. -/
lemma tsum_indicator_preimage_mul_eq_of_tsum_fiber_eq_zero {A B : Type*} (key : A → B) (coeff : A → ℝ)
    (weight : B → ℝ) (allowed : Set B) (hs : Summable fun a ↦ coeff a * weight (key a))
    (hZero : ∀ b ∉ allowed, (∑' a : {a // key a = b}, coeff a.val) = 0) :
    (∑' a, (key ⁻¹' allowed).indicator coeff a * weight (key a)) =
      ∑' a, coeff a * weight (key a) := by
  classical
  let kept := (key ⁻¹' allowed).indicator coeff
  have hKept : Summable fun a ↦ kept a * weight (key a) := by
    -- Masking coefficients and masking weighted terms are the same operation.
    refine (hs.indicator (key ⁻¹' allowed)).congr (fun a ↦ ?_)
    by_cases ha : key a ∈ allowed
    · have ha' : a ∈ key ⁻¹' allowed := ha
      simp only [kept, Set.indicator_of_mem ha']
    · have ha' : a ∉ key ⁻¹' allowed := ha
      simp only [kept, Set.indicator_of_notMem ha', zero_mul]
  rw [← tsum_tsum_fiber_mul key kept weight hKept, ← tsum_tsum_fiber_mul key coeff weight hs]
  refine tsum_congr (fun b ↦ congrArg (· * weight b) ?_)
  -- The entire fiber is kept or removed; no termwise vanishing is required.
  by_cases hb : b ∈ allowed
  · refine tsum_congr fun a ↦ Set.indicator_of_mem (Set.mem_preimage.mpr ?_) _
    simpa only [a.property] using hb
  · rw [hZero b hb]
    have hFiber (a : {a // key a = b}) : kept a.val = 0 := by
      refine Set.indicator_of_notMem (fun ha ↦ hb ?_) _
      simpa only [a.property] using Set.mem_preimage.mp ha
    simp only [hFiber, tsum_zero]

end ReasLib
