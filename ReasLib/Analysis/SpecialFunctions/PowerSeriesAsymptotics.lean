/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Order.Field

/-!
# Leading terms of generalized power series

Absolute summability permits regrouping terms with the same real exponent,
including cancellation within each group. For nonnegative, well-founded
weights, a series in inverse powers at infinity either vanishes eventually or
has a leading power determined by the first nonzero grouped coefficient.
In reciprocal coordinates, an eventually positive series tending to zero from
the right has a strictly positive leading exponent and coefficient.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-- If a weighting has finite sublevels, the first nonzero
grouped coefficient exists whenever the grouped coefficients do not all vanish. -/
lemma exists_least_nonzero_weight {ι : Type*} {weight : ι → ℝ}
    (finiteBelow : ∀ bound, {i | weight i ≤ bound}.Finite) (coeff : ι → ℝ)
    (nonzero : ∃ w, (∑' i : {i // weight i = w}, coeff i) ≠ 0) :
    ∃ w, (∑' i : {i // weight i = w}, coeff i) ≠ 0 ∧
      ∀ z < w, (∑' i : {i // weight i = z}, coeff i) = 0 := by
  classical
  -- Every nonzero grouped coefficient has at least one index carrying its weight.
  let grouped (w : ℝ) := ∑' i : {i // weight i = w}, coeff i
  have inImage {w : ℝ} (hw : grouped w ≠ 0) : w ∈ Set.range weight := by
    by_contra missing
    have emptyFiber : IsEmpty {i // weight i = w} := ⟨fun i ↦ missing ⟨i, i.property⟩⟩
    exact hw tsum_empty
  obtain ⟨w, hw⟩ := nonzero
  let candidates := ((finiteBelow w).image weight).toFinset.filter fun z ↦ grouped z ≠ 0
  have member {z : ℝ} (hz : z ≤ w) (hne : grouped z ≠ 0) : z ∈ candidates := by
    obtain ⟨i, hi⟩ := inImage hne
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨i, hi.le.trans hz, hi⟩, hne⟩
  -- Minimize only the nonzero fiber *sums*, not the individual coefficients.
  have nonempty : candidates.Nonempty := ⟨w, member le_rfl hw⟩
  have hmin := candidates.min'_mem nonempty
  refine ⟨candidates.min' nonempty, (Finset.mem_filter.mp hmin).2, fun z hz ↦ ?_⟩
  by_contra hne
  have leBound : candidates.min' nonempty ≤ w := candidates.min'_le _ (member le_rfl hw)
  exact (not_lt_of_ge (candidates.min'_le _ (member (hz.le.trans leBound) hne))) hz

/-- For nonnegative weights, absolute summability of `coeff i * base ^ (-weight i)`
at a positive base implies absolute summability at every larger input. -/
lemma summable_norm_mul_rpow_neg_of_le {ι : Type*} {weight coeff : ι → ℝ}
    (nonneg : ∀ index, 0 ≤ weight index) {base input : ℝ}
    (basePositive : 0 < base) (baseLE : base ≤ input)
    (absolutely : Summable fun index ↦ ‖coeff index * base ^ (-weight index)‖) :
    Summable fun index ↦ ‖coeff index * input ^ (-weight index)‖ := by
  -- The envelope is given by the absolute coefficients at the reference input.
  refine absolutely.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun index ↦ ?_
  rw [norm_mul, norm_mul, norm_of_nonneg (rpow_nonneg (basePositive.le.trans baseLE) _),
    norm_of_nonneg (rpow_nonneg basePositive.le _)]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos basePositive baseLE (neg_nonpos.mpr (nonneg index))) (norm_nonneg _)

/-- A summable monomial series can be regrouped
into one term per weight, with the coefficients summed over their weight fibers. -/
lemma tsum_rpow_by_weight {ι : Type*} (weight coeff : ι → ℝ) (input : ℝ)
    (converges : Summable fun index ↦ coeff index * input ^ (-weight index)) :
    (∑' index, coeff index * input ^ (-weight index)) =
      ∑' exponent : ℝ, (∑' index : {i // weight i = exponent}, coeff index) * input ^ (-exponent) := by
  -- Reindex by the sigma of the fibers, then factor out the common monomial in each fiber.
  let monomial (index : ι) := coeff index * input ^ (-weight index)
  let group := Equiv.sigmaFiberEquiv weight
  have summed : Summable (monomial ∘ group) := group.summable_iff.mpr converges
  have withinFiber (exponent : ℝ) :
      (∑' index : {i // weight i = exponent}, monomial index) =
        (∑' index : {i // weight i = exponent}, coeff index) * input ^ (-exponent) := by
    calc
      _ = ∑' index : {i // weight i = exponent}, coeff index * input ^ (-exponent) :=
        tsum_congr fun index ↦ congrArg (fun b : ℝ ↦ coeff index * input ^ (-b)) index.property
      _ = _ := tsum_mul_right
  calc
    _ = ∑' p, (monomial ∘ group) p := (group.tsum_eq monomial).symm
    _ = ∑' exponent : ℝ, ∑' index : {i // weight i = exponent}, monomial index :=
      (summed.tsum_sigma' fun exponent ↦ summed.sigma_factor exponent)
    _ = _ := tsum_congr withinFiber

/-- Grouping equal weights preserves absolute summability
at any input where the original coefficients are absolutely summable. -/
private lemma summable_norm_grouped_weights {ι : Type*} (weight coeff : ι → ℝ) (input : ℝ)
    (absolutely : Summable fun index ↦ ‖coeff index * input ^ (-weight index)‖) :
    Summable fun exponent : ℝ ↦
      ‖(∑' index : {i // weight i = exponent}, coeff index) * input ^ (-exponent)‖ := by
  -- The norm of each grouped term is bounded by the sum of norms in its fiber.
  let monomial (index : ι) := ‖coeff index * input ^ (-weight index)‖
  let group := Equiv.sigmaFiberEquiv weight
  have summed : Summable (monomial ∘ group) := group.summable_iff.mpr absolutely
  have outer : Summable fun exponent : ℝ ↦ ∑' index : {i // weight i = exponent}, monomial index :=
    summed.sigma
  refine outer.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun exponent ↦ ?_
  let term (index : {i // weight i = exponent}) := coeff index * input ^ (-exponent)
  have compare (index : {i // weight i = exponent}) : monomial index = ‖term index‖ :=
    congrArg (fun b : ℝ ↦ ‖coeff index * input ^ (-b)‖) index.property
  have fiber : Summable fun index : {i // weight i = exponent} ↦ monomial index :=
    summed.sigma_factor exponent
  have fiber' : Summable fun index ↦ ‖term index‖ := fiber.congr compare
  have scale : (∑' index, term index) =
      (∑' index : {i // weight i = exponent}, coeff index) * input ^ (-exponent) := tsum_mul_right
  calc
    _ = ‖∑' index, term index‖ := congrArg (fun value : ℝ ↦ ‖value‖) scale.symm
    _ ≤ ∑' index, ‖term index‖ := norm_tsum_le_tsum_norm fiber'
    _ = _ := tsum_congr fun index ↦ (compare index).symm

/-- If all coefficients below `leading` vanish, normalizing a
convergent real-power series by `leading` gives its coefficient in the limit. -/
private lemma tendsto_leading_grouped_coefficient {grouped : ℝ → ℝ} {leading base : ℝ}
    (basePositive : 0 < base) (vanish : ∀ exponent < leading, grouped exponent = 0)
    (absolutely : Summable fun exponent ↦ ‖grouped exponent * base ^ (-exponent)‖) :
    Tendsto (fun input : ℝ ↦ ∑' exponent : ℝ, grouped exponent * input ^ (leading - exponent))
      atTop (𝓝 (grouped leading)) := by
  classical
  -- Pointwise limits are zero away from the leading weight.
  let limit (exponent : ℝ) := if exponent = leading then grouped leading else 0
  have atEach (exponent : ℝ) :
      Tendsto (fun input : ℝ ↦ grouped exponent * input ^ (leading - exponent))
        atTop (𝓝 (limit exponent)) := by
    rcases lt_trichotomy exponent leading with below | same | above
    · simpa only [vanish exponent below, zero_mul, limit, ite_eq_right below.ne] using tendsto_const_nhds
    · subst exponent
      simpa only [sub_self, rpow_zero, mul_one, limit, ite_eq_left rfl] using tendsto_const_nhds
    · have heat := (tendsto_rpow_neg_atTop (sub_pos.mpr above)).const_mul (grouped exponent)
      simpa only [neg_sub, mul_zero, limit, ite_eq_right above.ne'] using heat
  -- Once the input is past the reference base, all surviving powers are nonincreasing.
  have boundSum : Summable fun exponent ↦ base ^ leading * ‖grouped exponent * base ^ (-exponent)‖ :=
    absolutely.mul_left _
  have boundEach : ∀ᶠ input : ℝ in atTop, ∀ exponent : ℝ,
      ‖grouped exponent * input ^ (leading - exponent)‖ ≤
        base ^ leading * ‖grouped exponent * base ^ (-exponent)‖ := by
    filter_upwards [eventually_ge_atTop base] with input inputLE exponent
    have aligned : base ^ (leading - exponent) = base ^ leading * base ^ (-exponent) :=
      sub_eq_add_neg leading exponent ▸ rpow_add basePositive _ _
    rw [norm_mul, norm_mul, norm_of_nonneg (rpow_nonneg (basePositive.le.trans inputLE) _),
      norm_of_nonneg (rpow_nonneg basePositive.le _), ← mul_left_comm, ← aligned]
    by_cases below : exponent < leading
    · rw [vanish exponent below, norm_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos basePositive inputLE (sub_nonpos.mpr (le_of_not_gt below)))
        (norm_nonneg _)
  have sumLimit : (∑' exponent, limit exponent) = grouped leading := by
    calc
      _ = limit leading := tsum_eq_single leading fun exponent different ↦ ite_eq_right different
      _ = _ := ite_eq_left rfl
  -- Tannery's theorem interchanges the limit with the absolutely dominated series.
  rw [← sumLimit]
  exact tendsto_tsum_of_dominated_convergence boundSum atEach boundEach

/-- A convergent series with nonnegative, well-founded weights
either vanishes on a tail or has a nonzero leading term with nonnegative weight. -/
lemma eventually_zero_or_leading_rpow_of_isWF {ι : Type*} (weight coeff : ι → ℝ)
    (nonneg : ∀ index, 0 ≤ weight index)
    (hWellFounded : (Set.range weight).IsWF) {base : ℝ} (basePositive : 0 < base)
    (absolutely : Summable fun index ↦ ‖coeff index * base ^ (-weight index)‖) :
    (∀ᶠ input : ℝ in atTop, (∑' i, coeff i * input ^ (-weight i)) = 0) ∨
      ∃ leading value : ℝ, 0 ≤ leading ∧ value ≠ 0 ∧ Tendsto
        (fun input : ℝ ↦ input ^ leading * (∑' i, coeff i * input ^ (-weight i)))
        atTop (𝓝 value) := by
  -- The original sum and the grouped sum agree on the entire convergence tail.
  let grouped (exponent : ℝ) := ∑' index : {i // weight i = exponent}, coeff index
  have regroup : ∀ᶠ input : ℝ in atTop,
      (∑' i, coeff i * input ^ (-weight i)) = ∑' exponent : ℝ, grouped exponent * input ^ (-exponent) := by
    filter_upwards [eventually_ge_atTop base] with input bound
    exact tsum_rpow_by_weight weight coeff input (summable_norm_mul_rpow_neg_of_le nonneg basePositive bound
      absolutely).of_norm
  let support := {exponent | grouped exponent ≠ 0}
  have hSub : support ⊆ Set.range weight := by
    intro exponent hExponent
    by_contra hMissing
    have hEmpty : IsEmpty {i // weight i = exponent} := ⟨fun i ↦ hMissing ⟨i, i.property⟩⟩
    exact hExponent tsum_empty
  by_cases hSupport : support.Nonempty
  · -- Minimize after grouping; each chosen weight still comes from an original index.
    have hWF := hWellFounded.mono hSub
    let leading := hWF.min hSupport
    have nonzero : leading ∈ support := hWF.min_mem hSupport
    have hNonneg : 0 ≤ leading := by
      obtain ⟨index, hEq⟩ := hSub nonzero
      rw [← hEq]
      exact nonneg index
    have vanish (exponent : ℝ) (hBelow : exponent < leading) : grouped exponent = 0 := by
      by_contra hNonzero
      exact hBelow.not_ge (hWF.min_le hSupport hNonzero)
    refine Or.inr ⟨leading, grouped leading, hNonneg, nonzero, ?_⟩
    refine (tendsto_leading_grouped_coefficient basePositive vanish
      (summable_norm_grouped_weights weight coeff base absolutely)).congr' ?_
    filter_upwards [regroup, eventually_ge_atTop base] with input same bound
    have scale (exponent : ℝ) :
        grouped exponent * input ^ (leading - exponent) =
          input ^ leading * (grouped exponent * input ^ (-exponent)) := by
      rw [sub_eq_add_neg, rpow_add (basePositive.trans_le bound), mul_left_comm]
    calc
      _ = ∑' exponent : ℝ, input ^ leading * (grouped exponent * input ^ (-exponent)) := tsum_congr scale
      _ = _ := tsum_mul_left
      _ = _ := congrArg (fun value : ℝ ↦ input ^ leading * value) same.symm
  · refine Or.inl (regroup.mono fun input same ↦ same.trans ?_)
    have everyZero (exponent : ℝ) : grouped exponent = 0 :=
      not_not.mp fun nonzero ↦ hSupport ⟨exponent, nonzero⟩
    simp only [everyZero, zero_mul, tsum_zero]

/-- A monomial series with nonnegative weights and finite
weight sublevels is either zero on a tail or has a nonzero leading power asymptote. -/
lemma eventually_zero_or_leading_rpow_of_finite_sublevels {ι : Type*} (weight coeff : ι → ℝ)
    (nonneg : ∀ index, 0 ≤ weight index)
    (finiteBelow : ∀ bound, {i | weight i ≤ bound}.Finite) {base : ℝ} (basePositive : 0 < base)
    (absolutely : Summable fun index ↦ ‖coeff index * base ^ (-weight index)‖) :
    (∀ᶠ input : ℝ in atTop, (∑' i, coeff i * input ^ (-weight i)) = 0) ∨
      ∃ leading value : ℝ, value ≠ 0 ∧ Tendsto
        (fun input : ℝ ↦ input ^ leading * (∑' i, coeff i * input ^ (-weight i)))
        atTop (𝓝 value) := by
  -- A decreasing sequence of realized weights stays in the finite initial sublevel.
  have hWF : (Set.range weight).IsWF := by
    refine Set.isWF_iff_no_descending_seq.mpr fun seq hAnti hRange ↦ ?_
    have hFin := ((finiteBelow (seq 0)).image weight).isWF
    refine Set.isWF_iff_no_descending_seq.mp hFin seq hAnti fun n ↦ ?_
    obtain ⟨index, hEq⟩ := hRange n
    exact ⟨index, hEq.le.trans (hAnti.antitone (Nat.zero_le n)), hEq⟩
  exact (eventually_zero_or_leading_rpow_of_isWF weight coeff nonneg hWF basePositive
    absolutely).imp_right fun ⟨leading, value, _, hValue, hLimit⟩ ↦ ⟨leading, value, hValue, hLimit⟩

/-- A positive germ vanishing at zero with a convergent
generalized-series expansion has strictly positive leading weight and coefficient. -/
lemma exists_pos_leading_rpow_of_series {ι : Type*} {f : ℝ → ℝ} (weight coeff : ι → ℝ)
    (hWeight : ∀ index, 0 ≤ weight index) (hWF : (Set.range weight).IsWF) {radius : ℝ}
    (hRadius : 0 < radius) (hSummable : Summable fun index ↦ ‖coeff index * radius ^ weight index‖)
    (hSeries : f =ᶠ[𝓝[>] 0] fun t ↦ ∑' index, coeff index * t ^ weight index)
    (hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t) (hZero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ Tendsto (fun t ↦ f t / t ^ a) (𝓝[>] 0) (𝓝 c) := by
  -- Use reciprocal coordinates to apply the leading-term theorem at infinity.
  have hSummableInv : Summable fun index ↦ ‖coeff index * radius⁻¹ ^ (-weight index)‖ := by
    simpa only [rpow_neg_eq_inv_rpow, inv_inv] using hSummable
  rcases eventually_zero_or_leading_rpow_of_isWF weight coeff hWeight hWF
      (inv_pos.mpr hRadius) hSummableInv with hVanishing | ⟨a, c, ha, hc, hLimit⟩
  · have hVanishingInv := tendsto_inv_nhdsGT_zero.eventually hVanishing
    obtain ⟨t, ht, hft, hEq⟩ := (hVanishingInv.and (hPos.and hSeries)).exists
    have hSeriesZero : (∑' index, coeff index * t ^ weight index) = 0 := by
      simpa only [rpow_neg_eq_inv_rpow, inv_inv] using ht
    exact (hft.ne' (hEq.trans hSeriesZero)).elim
  · have hLimitDiv : Tendsto (fun t ↦ f t / t ^ a) (𝓝[>] 0) (𝓝 c) := by
      refine (hLimit.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [hSeries, self_mem_nhdsWithin] with t hEq ht
      simp only [Function.comp_apply, inv_rpow ht.le, rpow_neg_eq_inv_rpow, inv_inv,
        div_eq_mul_inv, hEq, mul_comm]
    -- Positivity excludes a negative coefficient; vanishing excludes weight zero.
    have hcPos : 0 < c := lt_of_le_of_ne (ge_of_tendsto hLimitDiv (by
      filter_upwards [hPos, self_mem_nhdsWithin] with t hft ht
      exact div_nonneg hft.le (rpow_nonneg ht.le _))) hc.symm
    refine ⟨a, c, lt_of_le_of_ne ha ?_, hcPos, hLimitDiv⟩
    intro haZero
    subst a
    have hLimitF : Tendsto f (𝓝[>] 0) (𝓝 c) := by
      simpa only [rpow_zero, div_one] using hLimitDiv
    exact hc (tendsto_nhds_unique hLimitF hZero)

end Real
