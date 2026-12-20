/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.MonomialNormalization.Comparison
public import ReasLib.Analysis.Analytic.MixedMonomialChart
public import ReasLib.Analysis.Analytic.PowerFeatures
public import ReasLib.Analysis.Analytic.Multiindex
public import ReasLib.Analysis.InfiniteSum.WeightedFibers
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Extracting least exponents from mixed Taylor series

After substituting monomial features into a Taylor series, terms are grouped
by their real generalized exponent vector and their ordinary multiindex.
For a nonzero germ on the mixed orthant, finitely many square monomial changes
of variables cover the generalized unit cube and give a coordinatewise least
generalized exponent on each chart.

Factoring out that exponent leaves a quotient analytic in finitely many
monomial features. The ordinary series at the least exponent is recovered by a
diagonal limit in the generalized variables. Its nonzero coefficients give a
line in the ordinary variables on which the quotient has finite analytic order.
-/

public section

open scoped BigOperators Topology

namespace GeneralizedSemianalytic

open scoped NNReal ENNReal

/-- Multiindices whose pulled-back exponent dominates `β`
are the upward closure of finitely many admissible shifts. -/
private lemma existsFiniteAdmissibleMonomialShifts {I J : Type*} [Fintype I]
    (powers : I → J → ℝ) (nonneg : ∀ i j, 0 ≤ powers i j) (β : J → ℝ) :
    ∃ shifts : Finset (I → ℕ), ∀ m : I → ℕ,
      (∀ j, β j ≤ ∑ i, (m i : ℝ) * powers i j) ↔ ∃ s ∈ shifts, s ≤ m := by
  classical
  let admissible : Set (I → ℕ) := {m | ∀ j, β j ≤ ∑ i, (m i : ℝ) * powers i j}
  let minimal : Set (I → ℕ) := {m | Minimal (· ∈ admissible) m}
  -- Dickson's lemma ensures that the minimal admissible indices form a finite antichain.
  have hFinite : minimal.Finite :=
    (setOfPred_minimal_antichain (· ∈ admissible)).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE minimal)
  refine ⟨hFinite.toFinset, fun m ↦ ?_⟩
  constructor
  · intro hm
    obtain ⟨s, hsm, hs⟩ := (Set.isPWO_of_wellQuasiOrderedLE admissible).exists_le_minimal hm
    exact ⟨s, hFinite.mem_toFinset.mpr hs, hsm⟩
  · rintro ⟨s, hs, hsm⟩ j
    have hMin := hFinite.mem_toFinset.mp hs
    exact (hMin.1 j).trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsm i)) (nonneg i j))

/-- Restricting to a Taylor multiindex orthant and shifting
its origin preserves absolute summability at a positive polyradius. -/
private lemma summableShiftedTaylorMajorant {I : Type*} [Fintype I] {ρ : I → ℝ}
    (hRadius : ∀ i, 0 < ρ i) (coeff : (I → ℕ) → ℝ) (shift : I → ℕ)
    (hSum : Summable (fun m ↦ |coeff m| * ∏ i, ρ i ^ m i)) :
    Summable (fun m ↦ |coeff (m + shift)| * ∏ i, ρ i ^ m i) := by
  -- Restrict to the translated orthant, then remove the fixed weight of `shift`.
  let factor := ∏ i, ρ i ^ shift i
  have hFactor : 0 < factor := Finset.prod_pos fun i _ ↦ pow_pos (hRadius i) _
  refine ((hSum.comp_injective (add_left_injective shift)).mul_right factor⁻¹).congr ?_
  intro m
  have hWeight : (∏ i, ρ i ^ (m + shift) i) = (∏ i, ρ i ^ m i) * factor := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, factor]
  rw [Function.comp_apply, hWeight, ← mul_assoc (|coeff (m + shift)|),
    mul_assoc (|coeff (m + shift)| * ∏ i, ρ i ^ m i), mul_inv_cancel₀ hFactor.ne', mul_one]

/-- A continuous factor obtained by removing `s ^ base`
from a right-sided generalized power series retains exactly the terms of exponent
`base` at zero, provided that no lower exponent has a nonzero coefficient. -/
private lemma eqTsumOfLeastExponentOfContinuousFactor {A : Type*}
    (exponent coeff : A → ℝ) {base radius : ℝ} (hRadius : 0 < radius)
    (hOrder : ∀ i, exponent i < base → coeff i = 0)
    (hSum : Summable fun i ↦ ‖coeff i * radius ^ exponent i‖)
    {quotient : ℝ → ℝ} (hCont : ContinuousAt quotient 0)
    (hFactor : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∑' i, coeff i * s ^ exponent i) = s ^ base * quotient s) :
    quotient 0 = ∑' i, {i | exponent i = base}.indicator coeff i := by
  classical
  let terms (s : ℝ) (i : A) := coeff i * s ^ (exponent i - base)
  let bound (i : A) := ‖coeff i * radius ^ exponent i‖ * (radius ^ base)⁻¹
  have hAtRadius (i : A) : ‖terms radius i‖ = bound i := by
    simp only [terms, bound, Real.rpow_sub hRadius, div_eq_mul_inv, ← mul_assoc, norm_mul,
      norm_inv, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hRadius base)]
  have hTermLimit (i : A) : Filter.Tendsto (fun s ↦ terms s i) (𝓝[>] 0)
      (𝓝 ({i | exponent i = base}.indicator coeff i)) := by
    rcases lt_trichotomy (exponent i) base with hlt | heq | hgt
    · have hi : i ∉ {j | exponent j = base} := hlt.ne
      simp only [terms, hOrder i hlt, zero_mul, Set.indicator_of_notMem hi, tendsto_const_nhds]
    · simp only [terms, heq, sub_self, Real.rpow_zero, mul_one,
        Set.indicator_of_mem (s := {j | exponent j = base}) heq, tendsto_const_nhds]
    · have hExp := sub_pos.mpr hgt
      have hPower := (Real.continuousAt_rpow_const 0 (exponent i - base) (.inr hExp.le)).tendsto
      have hLim : Filter.Tendsto (fun s ↦ coeff i * s ^ (exponent i - base))
          (𝓝[>] 0) (𝓝 (coeff i * 0 ^ (exponent i - base))) :=
        (tendsto_const_nhds.mul hPower).mono_left nhdsWithin_le_nhds
      have hNotMem : i ∉ {j | exponent j = base} := hgt.ne'
      simpa only [terms, Set.indicator_of_notMem hNotMem, Real.zero_rpow hExp.ne', mul_zero]
        using hLim
  have hBound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, ‖terms s i‖ ≤ bound i := by
    filter_upwards [Ioc_mem_nhdsGT hRadius] with s hs i
    rw [← hAtRadius]
    by_cases hlt : exponent i < base
    · simp only [terms, hOrder i hlt, zero_mul, le_rfl]
    · simp only [terms, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hs.1.le _), abs_of_nonneg (Real.rpow_nonneg hRadius.le _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hs.2 (sub_nonneg.mpr (le_of_not_gt hlt)))
        (abs_nonneg _)
  -- Cancel only on the positive ray, so no division at the boundary is used.
  have hQuot : (fun s ↦ ∑' i, terms s i) =ᶠ[𝓝[>] (0 : ℝ)] quotient := by
    filter_upwards [self_mem_nhdsWithin, hFactor] with s hs hEq
    have hsPos : 0 < s := hs
    have hSummand (i : A) : terms s i = (coeff i * s ^ exponent i) * (s ^ base)⁻¹ := by
      dsimp only [terms]
      rw [Real.rpow_sub hsPos, div_eq_mul_inv, mul_assoc]
    rw [tsum_congr hSummand, tsum_mul_right, hEq, mul_comm (s ^ base) (quotient s),
      mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hsPos base).ne', mul_one]
  exact tendsto_nhds_unique (hCont.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_tsum_of_dominated_convergence (hSum.mul_right _) hTermLimit hBound).congr' hQuot)

/-- Comparable exponent rows with equal coordinate totals
coincide. In particular the least generalized row can be read on a diagonal. -/
private lemma sumExponent_eq_iff_of_le {J : Type*} [Fintype J] {β row : J → ℝ}
    (hLe : β ≤ row) : (∑ j, row j) = ∑ j, β j ↔ row = β := by
  -- A strict inequality in any coordinate would strictly increase the sum.
  refine ⟨fun h ↦ le_antisymm ?_ hLe, fun h ↦ congrArg (fun e : J → ℝ ↦ ∑ j, e j) h⟩
  intro j
  by_contra! hj
  exact (Finset.sum_lt_sum (fun i _ ↦ hLe i) ⟨j, Finset.mem_univ _, hj⟩).ne' h

/-- The quotient of a grouped mixed series by its least
generalized monomial restricts to the ordinary series on the least row. -/
private lemma eqLeastCoefficientSeriesOfMonomialFactor {J O : Type*} [Fintype J]
    (β : J → ℝ) (coeff : (J → ℝ) × O → ℝ) (weight : O → ℝ)
    (hSupport : ∀ e, ¬ β ≤ e.1 → coeff e = 0) {radius : ℝ} (hRadius : 0 < radius)
    (hs : Summable fun e ↦ ‖coeff e * weight e.2 * radius ^ (∑ j, e.1 j)‖)
    {quotient : ℝ → ℝ} (hCont : ContinuousAt quotient 0)
    (hFactor : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∑' e, coeff e * weight e.2 * s ^ (∑ j, e.1 j)) = s ^ (∑ j, β j) * quotient s) :
    quotient 0 = ∑' o, coeff (β, o) * weight o := by
  classical
  let exponent (e : (J → ℝ) × O) : ℝ := ∑ j, e.1 j
  let total : ℝ := ∑ j, β j
  let a (e : (J → ℝ) × O) := coeff e * weight e.2
  have hOrder (e : (J → ℝ) × O) (he : exponent e < total) : a e = 0 := by
    have hNot : ¬ β ≤ e.1 := fun h ↦ he.not_ge (Finset.sum_le_sum fun j _ ↦ h j)
    simp only [a, hSupport e hNot, zero_mul]
  rw [eqTsumOfLeastExponentOfContinuousFactor exponent a hRadius hOrder hs hCont hFactor]
  -- Because all live rows dominate `β`, total equality selects exactly that row.
  let slice : Set ((J → ℝ) × O) := {e | e.1 = β}
  have hSelect (e : (J → ℝ) × O) :
      {e | exponent e = total}.indicator a e = slice.indicator a e := by
    by_cases he : β ≤ e.1
    · by_cases hEq : e.1 = β
      · have hTotal : e ∈ {p | exponent p = total} := (sumExponent_eq_iff_of_le he).mpr hEq
        exact (Set.indicator_of_mem hTotal _).trans (Set.indicator_of_mem (s := slice) hEq _).symm
      · have hTotal : e ∉ {p | exponent p = total} := fun h ↦ hEq ((sumExponent_eq_iff_of_le he).mp h)
        exact (Set.indicator_of_notMem hTotal _).trans
          (Set.indicator_of_notMem (s := slice) hEq _).symm
    · have hz : a e = 0 := by simp only [a, hSupport e he, zero_mul]
      simp only [Set.indicator_apply_eq_zero.mpr (fun _ ↦ hz)]
  rw [tsum_congr hSelect, ← tsum_subtype]
  let e : O ≃ slice :=
    { toFun := fun o ↦ ⟨(β, o), rfl⟩
      invFun := fun p ↦ p.val.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext p.property.symm rfl) }
  exact (e.tsum_eq _).symm

/-- A degree block with a nonzero coefficient is
nonzero at some point of the real unit polydisc. -/
private lemma existsNonzeroDegreeEvaluation {I : Type*} [Fintype I] {a : (I → ℕ) → ℝ}
    {m : I → ℕ} (hm : a m ≠ 0) : ∃ x : I → ℝ, ‖x‖ < 1 ∧
      (∑' v : {v : I → ℕ // ∑ i, v i = ∑ i, m i}, a v.val * ∏ i, x i ^ v.val i) ≠ 0 := by
  classical
  let degree := ∑ i, m i
  let block := {v : I → ℕ // ∑ i, v i = degree}
  -- Every coordinate of an index in the degree block is bounded by the total degree.
  have bounded (v : block) (i : I) : v.val i < degree + 1 := by
    exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := v.val)
      (fun j _ ↦ Nat.zero_le (v.val j)) (Finset.mem_univ i)).trans_eq v.property)
  have hFinite : Finite block := by
    refine Finite.of_injective (fun v i ↦ (⟨v.val i, bounded v i⟩ : Fin (degree + 1))) ?_
    intro left right equal
    exact Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun equal i))
  let enumeration : Fintype block := @Fintype.ofFinite _ hFinite
  let indices := @Finset.univ block enumeration
  let finsupp : (I → ℕ) ≃ (I →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let term (v : block) := MvPolynomial.monomial (finsupp v.val) (a v.val)
  let poly : MvPolynomial I ℝ := ∑ v ∈ indices, term v
  let atIndex : block := ⟨m, rfl⟩
  have hCoeff : poly.coeff (finsupp m) = a m := by
    dsimp only [poly]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem atIndex (@Finset.mem_univ block enumeration atIndex)]
    · simp only [term, atIndex, MvPolynomial.coeff_monomial, ite_true]
    · intro v _ hv
      have hNe : finsupp v.val ≠ finsupp m := fun h ↦ hv (Subtype.ext (finsupp.injective h))
      simp only [term, MvPolynomial.coeff_monomial, ite_eq_right hNe]
  have hPoly : poly ≠ 0 := by
    intro hz
    apply hm
    rw [← hCoeff, hz]
    exact map_zero (MvPolynomial.coeffAddMonoidHom (finsupp m))
  have hEval (x : I → ℝ) : MvPolynomial.eval x poly =
      ∑' v : block, a v.val * ∏ i, x i ^ v.val i := by
    have hSum : HasSum (fun v : block ↦ a v.val * ∏ i, x i ^ v.val i)
        (∑ v ∈ indices, a v.val * ∏ i, x i ^ v.val i) :=
      @hasSum_fintype ℝ block _ _ enumeration _ _ _
    rw [hSum.tsum_eq]
    have hTerm (v : block) : MvPolynomial.eval x (term v) = a v.val * ∏ i, x i ^ v.val i := by
      dsimp only [term]
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [finsupp, Finsupp.coe_equivFunOnFinite_symm]
    simp only [poly, map_sum, hTerm]
  -- Polynomial extensionality on the box rules out vanishing at every direction.
  by_contra! hZero
  apply hPoly
  refine MvPolynomial.funext_set (fun _ ↦ Set.Ioo (-1 : ℝ) 1)
    (fun _ ↦ Set.Ioo_infinite (neg_lt_self zero_lt_one)) (fun x hx ↦ ?_)
  have hNorm : ‖x‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i ↦
    (Real.norm_eq_abs _).symm ▸ abs_lt.mpr (hx i (Set.mem_univ i))
  simpa only [hEval, map_zero] using hZero x hNorm

set_option maxHeartbeats 1000000 in
/-- A real series on a positive polydisc with a live
multiindex coefficient has a line of finite analytic order. -/
private lemma existsFiniteOrderLineOfNonzeroMultiindexCoeff {I : Type*} [Fintype I]
    {ρ : I → ℝ} (hρ : ∀ i, 0 < ρ i) {a : (I → ℕ) → ℝ}
    (ha : Summable fun m ↦ |a m| * ∏ i, ρ i ^ m i) {m : I → ℕ} (hm : a m ≠ 0)
    {f : (I → ℝ) → ℝ}
    (hSeries : ∀ᶠ x in 𝓝 (0 : I → ℝ), f x = ∑' m, a m * ∏ i, x i ^ m i) :
    ∃ (direction : I → ℝ) (d : ℕ), analyticOrderAt (fun t : ℝ ↦ f (t • direction)) 0 = (d : ℕ∞) := by
  -- Rescale to unit radius, without altering which coefficients are nonzero.
  let b (v : I → ℕ) := a v * ∏ i, ρ i ^ v i
  have hb : Summable fun v ↦ |b v| := ha.congr fun v ↦ by
    simp only [b, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hρ i).le _)]
  have hbm : b m ≠ 0 := mul_ne_zero hm (Finset.prod_pos fun i _ ↦ pow_pos (hρ i) _).ne'
  obtain ⟨u, hSmall, hu⟩ := existsNonzeroDegreeEvaluation hbm
  let degree (v : I → ℕ) := ∑ i, v i
  let coeff (v : I → ℕ) := b v * ∏ i, u i ^ v i
  let c (n : ℕ) := ∑' v : {v // degree v = n}, coeff v.val
  have hCoeff : Summable fun v ↦ ‖coeff v‖ := hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (by
    intro v
    dsimp only [coeff]
    rw [norm_mul, Real.norm_eq_abs (b v), norm_prod]
    refine mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) ?_)
    exact fun i _ ↦ (norm_pow_le _ _).trans
      (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm u i).trans hSmall.le)))
  -- Group the line coefficients by total degree and use their scalar power series.
  have hC : Summable fun n ↦ ‖c n‖ := by
    simpa only [c, mul_one] using ReasLib.summable_norm_tsum_fiber_mul degree coeff (fun _ ↦ 1)
      (by simpa only [mul_one] using hCoeff)
  let series := FormalMultilinearSeries.ofScalars ℝ c
  have hRadius : (1 : ℝ≥0∞) ≤ series.radius := by
    simpa only [ENNReal.coe_one] using series.le_radius_of_summable_norm (r := 1) (by
      simpa only [series, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using hC)
  let direction : I → ℝ := ρ * u
  let scaledLine := (ContinuousLinearMap.id ℝ ℝ).smulRight direction
  have hEq : series.sum =ᶠ[𝓝 (0 : ℝ)] f ∘ scaledLine := by
    have hAtScale : ∀ᶠ x in 𝓝 (scaledLine 0), f x = ∑' v, a v * ∏ i, x i ^ v i := by
      simpa only [map_zero] using hSeries
    have hNear := scaledLine.continuous.continuousAt.tendsto.eventually hAtScale
    filter_upwards [hNear, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht htBall
    have htSmall : ‖t‖ ≤ 1 := (mem_ball_zero_iff.mp htBall).le
    have htSum : Summable fun v ↦ coeff v * t ^ degree v := by
      have hWeighted : Summable fun v ↦ ‖coeff v * t ^ degree v‖ := by
        refine hCoeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) htSmall)
      exact hWeighted.of_norm
    calc
      series.sum t = ∑' n, c n * t ^ n := by
        simpa only [series, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul] using
          FormalMultilinearSeries.ofScalars_sum_eq c t
      _ = ∑' v, coeff v * t ^ degree v :=
        ReasLib.tsum_tsum_fiber_mul degree coeff (fun n ↦ t ^ n) htSum
      _ = f (scaledLine t) := by
        refine (tsum_congr fun v ↦ ?_).trans ht.symm
        dsimp only [coeff, b, degree, scaledLine, direction, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring
  have hLine := (series.hasFPowerSeriesOnBall (zero_lt_one.trans_le hRadius)).hasFPowerSeriesAt.congr hEq
  have hFinite : analyticOrderAt (f ∘ scaledLine) 0 ≠ ⊤ := by
    intro hTop
    have hZero : HasFPowerSeriesAt 0 series 0 :=
      hLine.congr ((analyticOrderAt_eq_top.mp hTop).mono fun _ ht ↦ ht)
    apply hu
    simpa only [series, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, c, coeff]
      using hZero.apply_eq_zero (degree m) 1
  refine ⟨direction, (analyticOrderAt (f ∘ scaledLine) 0).toNat, ?_⟩
  exact (ENat.natCast_toNat hFinite).symm

/-- On a nonnegative diagonal a mixed Taylor monomial
is a scalar power times its signed ordinary monomial. -/
private lemma mixedPowerMonomialDiag {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]
    {powers : G → J → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j)
    {s : ℝ} (hs : 0 ≤ s) (y : O → ℝ) (m : G ⊕ O → ℕ) :
    (∏ i, ReasLib.PowerFeatures.eval powers (fun _ ↦ s) y i ^ m i) =
      (∏ o, y o ^ (ReasLib.PowerFeatures.monomialKey powers m).2 o) * s ^ (∑ j, (ReasLib.PowerFeatures.monomialKey powers m).1 j) := by
  -- Use the sum of the generalized exponents; the ordinary factors are unchanged.
  rw [ReasLib.PowerFeatures.prod_eval_pow_eq hPowers (fun _ ↦ hs), mul_comm, Real.rpow_sum_of_nonneg hs]
  exact fun _ _ ↦ Finset.sum_nonneg fun g _ ↦ mul_nonneg (Nat.cast_nonneg _) (hPowers g _)

/-- A mixed power series has summably majorized grouped
coefficients when evaluated at any point in its closed polydisc. -/
private lemma summableGroupedMixedCoefficients {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]
    {powers : G → J → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j)
    {r : ℝ} (hr : 0 ≤ r) {y : O → ℝ} {ρ : G ⊕ O → ℝ}
    (hInside : ∀ i, |ReasLib.PowerFeatures.eval powers (fun _ ↦ r) y i| ≤ ρ i)
    (a : (G ⊕ O → ℕ) → ℝ) (ha : Summable fun m ↦ |a m| * ∏ i, ρ i ^ m i) :
    Summable fun e : (J → ℝ) × (O → ℕ) ↦
      ‖(∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = e}, a m.val) * (∏ o, y o ^ e.2 o) *
        r ^ (∑ j, e.1 j)‖ := by
  -- Pass the absolute majorant through grouping, using the diagonal evaluation.
  let weight (e : (J → ℝ) × (O → ℕ)) := (∏ o, y o ^ e.2 o) * r ^ (∑ j, e.1 j)
  have hWeighted : Summable fun m ↦ ‖a m * weight (ReasLib.PowerFeatures.monomialKey powers m)‖ := by
    refine (ReasLib.MultiindexSeries.summable_norm_eval hInside ha).congr fun m ↦ ?_
    rw [mixedPowerMonomialDiag hPowers hr y]
  simpa only [weight, mul_assoc] using
    ReasLib.summable_norm_tsum_fiber_mul (ReasLib.PowerFeatures.monomialKey powers) a weight hWeighted

/-- On the ordinary slice, the coefficient series of a
least generalized row has the original ordinary polyradius as a majorant. -/
private lemma summableLeastOrdinaryCoeff {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]
    {powers : G → J → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j)
    {r : ℝ} (hr : 0 < r) {ρ : G ⊕ O → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hInside : ∀ g, |ReasLib.PowerFeatures.eval powers (fun _ ↦ r) (fun o ↦ ρ (.inr o)) (.inl g)| ≤ ρ (.inl g))
    (a : (G ⊕ O → ℕ) → ℝ) (ha : Summable fun m ↦ |a m| * ∏ i, ρ i ^ m i)
    (β : J → ℝ) : Summable fun v : O → ℕ ↦
      |∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = (β, v)}, a m.val| * ∏ o, ρ (.inr o) ^ v o := by
  have hIn : ∀ i, |ReasLib.PowerFeatures.eval powers (fun _ ↦ r) (fun o ↦ ρ (.inr o)) i| ≤ ρ i := by
    intro i
    cases i with
    | inl g => exact hInside g
    | inr o => exact (abs_of_pos (hρ (.inr o))).le
  have hGrouped := summableGroupedMixedCoefficients hPowers hr.le hIn a ha
  have hInjective : Function.Injective (fun v : O → ℕ ↦ (β, v)) := fun _ _ h ↦ congrArg Prod.snd h
  -- Extract the row at `β` and remove its single positive diagonal weight.
  refine ((hGrouped.comp_injective hInjective).mul_right (r ^ (∑ j, β j))⁻¹).congr fun v ↦ ?_
  have hProd : 0 ≤ ∏ o, ρ (.inr o) ^ v o := Finset.prod_nonneg fun o _ ↦ pow_nonneg (hρ (.inr o)).le _
  have hPow : 0 < r ^ (∑ j, β j) := Real.rpow_pos_of_pos hr _
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hProd, abs_of_pos hPow,
    mul_assoc, mul_inv_cancel₀ hPow.ne', mul_one]

/-- A continuous least monomial quotient of a mixed
Taylor series has finite order on an ordinary line when the least row is live. -/
private lemma existsFiniteOrderLineOfLeastMixedRow {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]
    {powers : G → J → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j)
    {r : ℝ} (hr : 0 < r) {ρ : G ⊕ O → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hInside : ∀ g, |ReasLib.PowerFeatures.eval powers (fun _ ↦ r) (fun o ↦ ρ (.inr o)) (.inl g)| ≤ ρ (.inl g))
    (a : (G ⊕ O → ℕ) → ℝ) (ha : Summable fun m ↦ |a m| * ∏ i, ρ i ^ m i)
    (β : J → ℝ) (hβ : 0 ≤ β)
    (hSupport : ∀ e : (J → ℝ) × (O → ℕ), ¬ β ≤ e.1 →
      (∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = e}, a m.val) = 0)
    {v : O → ℕ} (hLive : (∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = (β, v)}, a m.val) ≠ 0)
    {q : GeneralizedSemianalytic.MixedAxes J O → ℝ}
    (hLocal : ∀ᶠ y in 𝓝 (0 : O → ℝ), ContinuousAt (fun s : ℝ ↦ q (fun _ ↦ s, y)) 0 ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (∑' m, a m * ∏ i, ReasLib.PowerFeatures.eval powers (fun _ ↦ s) y i ^ m i) =
          (∏ _j : J, s ^ β _j) * q (fun _ ↦ s, y)) :
    ∃ (direction : O → ℝ) (d : ℕ), analyticOrderAt (fun t : ℝ ↦ q (0, t • direction)) 0 = (d : ℕ∞) := by
  let coeff (e : (J → ℝ) × (O → ℕ)) := ∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = e}, a m.val
  refine existsFiniteOrderLineOfNonzeroMultiindexCoeff (f := fun y ↦ q (0, y)) (fun o ↦ hρ (.inr o))
    (summableLeastOrdinaryCoeff hPowers hr hρ hInside a ha β) hLive ?_
  have hBox : ∀ᶠ y in 𝓝 (0 : O → ℝ), ∀ o, |y o| < ρ (.inr o) := by
    exact Filter.eventually_all.mpr fun o ↦ ((continuous_apply o).abs.continuousAt.eventually_lt
      continuousAt_const) (by simpa only [Pi.zero_apply, abs_zero] using hρ (.inr o))
  filter_upwards [hLocal, hBox] with y hy hBoxY
  let weight (v : O → ℕ) := ∏ o, y o ^ v o
  have hIn (s : ℝ) (hs : s ∈ Set.Icc 0 r) :
      ∀ i, |ReasLib.PowerFeatures.eval powers (fun _ ↦ s) y i| ≤ ρ i := by
    intro i
    cases i with
    | inr o => exact (hBoxY o).le
    | inl g =>
      refine le_trans ?_ (hInside g)
      simp only [ReasLib.PowerFeatures.eval, Sum.elim_inl,
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg hs.1 (powers g j)),
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg hr.le (powers g j))]
      exact Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg hs.1 (powers g j))
        (fun j _ ↦ Real.rpow_le_rpow hs.1 hs.2 (hPowers g j))
  refine eqLeastCoefficientSeriesOfMonomialFactor β coeff weight hSupport hr
    (summableGroupedMixedCoefficients hPowers hr.le (hIn r ⟨hr.le, le_rfl⟩) a ha) hy.1 ?_
  -- Regroup on the ray before reading the least row at its endpoint.
  filter_upwards [Ioc_mem_nhdsGT hr, hy.2] with s hs hFactor
  let w (e : (J → ℝ) × (O → ℕ)) := weight e.2 * s ^ (∑ j, e.1 j)
  have hEval (m : G ⊕ O → ℕ) :
      a m * w (ReasLib.PowerFeatures.monomialKey powers m) = a m * ∏ i, ReasLib.PowerFeatures.eval powers (fun _ ↦ s) y i ^ m i :=
    congrArg (a m * ·) (mixedPowerMonomialDiag hPowers hs.1.le y m).symm
  have hSum := (ReasLib.MultiindexSeries.summable_norm_eval (hIn s ⟨hs.1.le, hs.2⟩) ha).of_norm
  have hRegroup := ReasLib.tsum_tsum_fiber_mul (ReasLib.PowerFeatures.monomialKey powers) a w (hSum.congr fun m ↦ (hEval m).symm)
  simpa only [w, weight, coeff, ← mul_assoc, hEval, ← Real.rpow_sum_of_nonneg hs.1.le (fun j _ ↦ hβ j)]
    using hRegroup.trans ((tsum_congr hEval).trans hFactor)

/-- Old feature coordinates in a mixed Taylor input,
followed by the ordinary coordinates. -/
private def oldTaylorInputs {G O S : Type*} (z : GeneralizedSemianalytic.MixedAxes (G ⊕ S) O) : G ⊕ O → ℝ :=
  Sum.elim (z.1 ∘ Sum.inl) z.2

/-- The reader of a least monomial quotient uses one
new feature for each residual exponent. -/
private noncomputable def leastQuotientReader {G O : Type*} [Fintype O]
    (shifts : Finset (G ⊕ O → ℕ)) (tail : (G ⊕ O → ℕ) → (G ⊕ O → ℝ) → ℝ)
    (z : GeneralizedSemianalytic.MixedAxes (G ⊕ ↑shifts) O) : ℝ :=
  ∑ s : ↑shifts, z.1 (.inr s) * (∏ o, z.2 o ^ s.val (.inr o)) * tail s.val (oldTaylorInputs z)

/-- Analytic tails give an analytic quotient reader on
the preimage of their polydisc. -/
private lemma analyticAtLeastQuotientReader {G O : Type*} [Fintype G] [Fintype O]
    {ρ : G ⊕ O → ℝ} (shifts : Finset (G ⊕ O → ℕ))
    {tail : (G ⊕ O → ℕ) → (G ⊕ O → ℝ) → ℝ}
    (hTail : ∀ s ∈ shifts, AnalyticOnNhd ℝ (tail s) {w | ∀ i, |w i| < ρ i})
    {z : GeneralizedSemianalytic.MixedAxes (G ⊕ ↑shifts) O} (hz : ∀ i, |oldTaylorInputs z i| < ρ i) :
    AnalyticAt ℝ (leastQuotientReader shifts tail) z := by
  -- Project onto the old inputs and multiply each tail by its new feature.
  have hOrd (o : O) : AnalyticAt ℝ (fun z : GeneralizedSemianalytic.MixedAxes (G ⊕ ↑shifts) O ↦ z.2 o) z :=
    ((ContinuousLinearMap.proj o : (O → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  have hOld : AnalyticAt ℝ oldTaylorInputs z := by
    refine AnalyticAt.pi fun i ↦ ?_
    cases i with
    | inl g => exact analyticAt_mixedFeatureProjection (.inl g) z
    | inr o => exact hOrd o
  refine Finset.analyticAt_fun_sum _ fun s _ ↦ ?_
  exact ((analyticAt_mixedFeatureProjection (.inr s) z).mul
    (Finset.analyticAt_fun_prod _ fun o _ ↦ (hOrd o).pow _)).mul
      ((hTail s.val s.property _ hz).comp hOld)

/-- Nonzero nonnegative exponent rows vanish at the
generalized origin, so any positive polyradius contains a small positive diagonal. -/
private lemma mixedPowerFeatures_eventually_diag_lt {G J : Type*} [Fintype G] [Fintype J]
    {powers : G → J → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j) (hRows : ∀ g, powers g ≠ 0)
    {ρ : G → ℝ} (hρ : ∀ g, 0 < ρ g) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ g, |∏ j, s ^ powers g j| < ρ g := by
  -- A strictly positive exponent forces a zero factor at the origin.
  refine Filter.eventually_all.mpr fun g ↦ ?_
  have hZero : (∏ j, (0 : ℝ) ^ powers g j) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hRows g)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Real.zero_rpow hj)
  have hCont : Continuous (fun s : ℝ ↦ ∏ j, s ^ powers g j) :=
    continuous_finsetProd _ fun j _ ↦ Real.continuous_rpow_const (hPowers g j)
  refine hCont.abs.continuousAt.eventually_lt continuousAt_const ?_
  simpa only [hZero, abs_zero] using hρ g

/-- Factoring a least live row of a mixed Taylor series
gives an analytic reader in finitely many monomial features. At the mixed origin
the reader pullback has finite order along an ordinary line. -/
private lemma existsAnalyticLeastMixedQuotient {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]
    {powers : G → J → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j) (hRows : ∀ g, powers g ≠ 0)
    {ρ : G ⊕ O → ℝ} (hρ : ∀ i, 0 < ρ i)
    (a : (G ⊕ O → ℕ) → ℝ) (ha : Summable fun m ↦ |a m| * ∏ i, ρ i ^ m i)
    (β : J → ℝ) (hβ : 0 ≤ β)
    (hSupport : ∀ e : (J → ℝ) × (O → ℕ), ¬ β ≤ e.1 →
      (∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = e}, a m.val) = 0)
    {v : O → ℕ} (hLive : (∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = (β, v)}, a m.val) ≠ 0) :
    ∃ (b : ℕ) (rows : Fin b → J → ℝ) (read : GeneralizedSemianalytic.MixedAxes (Fin b) O → ℝ),
      (∀ i j, 0 ≤ rows i j) ∧
      (∀ x y, (∀ i, |ReasLib.PowerFeatures.eval powers x y i| < ρ i) →
        AnalyticAt ℝ read (monomialFeatureLift rows (x, y))) ∧
      (∀ x y, 0 ≤ x → (∀ i, |ReasLib.PowerFeatures.eval powers x y i| < ρ i) →
        (∑' m, a m * ∏ i, ReasLib.PowerFeatures.eval powers x y i ^ m i) =
          (∏ j, x j ^ β j) * read (monomialFeatureLift rows (x, y))) ∧
      ∃ (direction : O → ℝ) (d : ℕ), analyticOrderAt
        (fun t : ℝ ↦ read (monomialFeatureLift rows (0, t • direction))) 0 = (d : ℕ∞) := by
  classical
  -- Use Dickson's lemma on the Taylor indices and append the residual rows.
  let powerAll : G ⊕ O → J → ℝ := Sum.elim powers 0
  have hPowerAll (i j) : 0 ≤ powerAll i j := by
    cases i with
    | inl g => exact hPowers g j
    | inr _ => exact le_rfl
  obtain ⟨shifts, hShifts⟩ := existsFiniteAdmissibleMonomialShifts powerAll hPowerAll β
  have hCover (m : G ⊕ O → ℕ) : β ≤ (ReasLib.PowerFeatures.monomialKey powers m).1 ↔ ∃ s ∈ shifts, s ≤ m := by
    simpa only [Pi.le_def, Fintype.sum_sum_type, powerAll, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, ReasLib.PowerFeatures.monomialKey] using hShifts m
  obtain ⟨tail, hTail, hFactor⟩ := ReasLib.PowerFeatures.exists_finite_monomial_quotient hρ hPowers hβ a ha hSupport
    shifts hCover (fun s _ ↦ summableShiftedTaylorMajorant hρ a s ha)
  let all : G ⊕ ↑shifts → J → ℝ := Sum.elim powers (fun s j ↦ (ReasLib.PowerFeatures.monomialKey powers s.val).1 j - β j)
  let e := Fintype.equivFin (G ⊕ ↑shifts)
  let rows : Fin (Fintype.card (G ⊕ ↑shifts)) → J → ℝ := all ∘ e.symm
  let reindex (z : GeneralizedSemianalytic.MixedAxes (Fin (Fintype.card (G ⊕ ↑shifts))) O) : GeneralizedSemianalytic.MixedAxes (G ⊕ ↑shifts) O :=
    (z.1 ∘ e, z.2)
  let read := leastQuotientReader shifts tail ∘ reindex
  let q := read ∘ monomialFeatureLift rows
  have hAll (i j) : 0 ≤ all i j := by
    cases i with
    | inl g => exact hPowers g j
    | inr s => exact sub_nonneg.mpr ((hCover s.val).mpr ⟨s.val, s.property, le_rfl⟩ j)
  have hReadMap (x : J → ℝ) (y : O → ℝ) :
      reindex (monomialFeatureLift rows (x, y)) = monomialFeatureLift all (x, y) := by
    simp only [reindex, rows, monomialFeatureLift, Function.comp_def, Equiv.symm_apply_apply]
  have hAnalytic (x : J → ℝ) (y : O → ℝ) (hIn : ∀ i, |ReasLib.PowerFeatures.eval powers x y i| < ρ i) :
      AnalyticAt ℝ read (monomialFeatureLift rows (x, y)) := by
    have hAt : AnalyticAt ℝ (leastQuotientReader shifts tail) (monomialFeatureLift all (x, y)) :=
      analyticAtLeastQuotientReader shifts hTail hIn
    have hMap (z) : AnalyticAt ℝ reindex z :=
      (AnalyticAt.pi fun i ↦ analyticAt_mixedFeatureProjection (e i) z).prod analyticAt_snd
    exact hAt.comp_of_eq (hMap _) (hReadMap x y)
  have hEval (x : J → ℝ) (y : O → ℝ) (hx : 0 ≤ x)
      (hIn : ∀ i, |ReasLib.PowerFeatures.eval powers x y i| < ρ i) :
      (∑' m, a m * ∏ i, ReasLib.PowerFeatures.eval powers x y i ^ m i) = (∏ j, x j ^ β j) * q (x, y) := by
    dsimp only [q, read, Function.comp_apply]
    rw [hReadMap]
    rw [hFactor x y hx hIn]
    refine congrArg ((∏ j, x j ^ β j) * ·) ?_
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  refine ⟨_, rows, read, fun i j ↦ hAll (e.symm i) j, hAnalytic, hEval, ?_⟩
  have hDiag := mixedPowerFeatures_eventually_diag_lt hPowers hRows (fun g ↦ hρ (.inl g))
  obtain ⟨r, hr, hR⟩ : ∃ r : ℝ, 0 < r ∧ ∀ g, |∏ j, r ^ powers g j| < ρ (.inl g) :=
    (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioi 0)
      (hDiag.filter_mono nhdsWithin_le_nhds)).exists
  have hAtZero := hDiag.self_of_nhds
  -- Invoke the least-row certificate while keeping the analytic reader opaque.
  refine existsFiniteOrderLineOfLeastMixedRow hPowers hr hρ (fun g ↦ (hR g).le) a ha β hβ
    hSupport hLive (q := q) ?_
  have hBox : ∀ᶠ y in 𝓝 (0 : O → ℝ), ∀ o, |y o| < ρ (.inr o) := by
    exact Filter.eventually_all.mpr fun o ↦ ((continuous_apply o).abs.continuousAt.eventually_lt
      continuousAt_const) (by simpa only [Pi.zero_apply, abs_zero] using hρ (.inr o))
  filter_upwards [hBox] with y hy
  have hIn (s : ℝ) (hs : ∀ g, |∏ j, s ^ powers g j| < ρ (.inl g)) (i : G ⊕ O) :
      |ReasLib.PowerFeatures.eval powers (fun _ ↦ s) y i| < ρ i := by
    cases i with
    | inl g => exact hs g
    | inr o => exact hy o
  constructor
  · have hLift : Continuous (monomialFeatureLift (κ := O) rows) :=
      continuous_monomialFeatureLift (fun i j ↦ hAll (e.symm i) j)
    have hRay : Continuous (fun s : ℝ ↦ ((fun _ : J ↦ s), y)) :=
      (continuous_pi fun _ ↦ continuous_id).prodMk continuous_const
    have hQ : ContinuousAt q (0, y) :=
      (hAnalytic 0 y (hIn 0 hAtZero)).continuousAt.comp hLift.continuousAt
    exact hQ.comp_of_eq hRay.continuousAt rfl
  · filter_upwards [self_mem_nhdsWithin, hDiag.filter_mono nhdsWithin_le_nhds] with s hs hS
    exact hEval (fun _ ↦ s) y (fun _ ↦ (Set.mem_Ioi.mp hs).le) (hIn s hS)

/-- Injective changes of the key of a grouped sum
preserve its coefficient at every transported key. -/
private lemma groupedCoefficient_comp_injective {A B C : Type*} (key : A → B) (coeff : A → ℝ)
    {transport : B → C} (hInjective : Function.Injective transport) (value : B) :
    (∑' a : {a // (transport ∘ key) a = transport value}, coeff a.val) =
      ∑' a : {a // key a = value}, coeff a.val := by
  -- The equivalence leaves the index, and hence the summand, unchanged.
  let e := Equiv.subtypeEquivRight (fun a : A ↦
    (hInjective.eq_iff : transport (key a) = transport value ↔ key a = value))
  exact (e.tsum_eq fun a ↦ coeff a.val)

/-- A nonzero summable evaluation has a live grouped
Taylor coefficient on a generalized row. -/
private lemma existsLiveMixedTaylorRow {G O : Type*} [Fintype G] [Fintype O] {n : ℕ}
    {powers : G → Fin n → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j)
    (coeff : (G ⊕ O → ℕ) → ℝ) {ρ : G ⊕ O → ℝ}
    (hSummable : Summable fun m ↦ |coeff m| * ∏ i, ρ i ^ m i)
    {x : Fin n → ℝ} (hx : 0 ≤ x) {y : O → ℝ}
    (hSmall : ∀ i, |ReasLib.PowerFeatures.eval powers x y i| ≤ ρ i)
    (hNonzero : (∑' m, coeff m * ∏ i, ReasLib.PowerFeatures.eval powers x y i ^ m i) ≠ 0) :
    ∃ (row : Fin n → ℝ) (v : O → ℕ),
      (∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = (row, v)}, coeff m.val) ≠ 0 := by
  -- Regroup the absolutely summable evaluation. If every group is zero, so is the value.
  let weight (key : (Fin n → ℝ) × (O → ℕ)) := (∏ j, x j ^ key.1 j) * ∏ o, y o ^ key.2 o
  have hEval (m) : (∏ i, ReasLib.PowerFeatures.eval powers x y i ^ m i) =
      weight (ReasLib.PowerFeatures.monomialKey powers m) := ReasLib.PowerFeatures.prod_eval_pow_eq hPowers hx y m
  have hEvalSum : Summable fun m ↦ coeff m * weight (ReasLib.PowerFeatures.monomialKey powers m) := by
    simpa only [hEval] using (ReasLib.MultiindexSeries.summable_norm_eval hSmall hSummable).of_norm
  by_contra! hZero
  apply hNonzero
  simp only [hEval, ← ReasLib.tsum_tsum_fiber_mul (ReasLib.PowerFeatures.monomialKey powers) coeff weight hEvalSum]
  refine (tsum_congr ?_).trans tsum_zero
  intro key
  obtain ⟨row, v⟩ := key
  rw [hZero row v, zero_mul]

/-- A square comparison transports mixed Taylor keys
by a linear pullback of the generalized row and leaves ordinary keys fixed. -/
private lemma mixedMonomialKey_comparison {G O : Type*} [Fintype G] {n : ℕ}
    (powers : G → Fin n → ℝ) (rays : Fin n → Fin n → ℝ) (m : G ⊕ O → ℕ) :
    ReasLib.PowerFeatures.monomialKey (fun g j ↦ ∑ i, powers g i * rays j i) m =
      ((fun j ↦ ∑ i, (ReasLib.PowerFeatures.monomialKey powers m).1 i * rays j i),
        (ReasLib.PowerFeatures.monomialKey powers m).2) := by
  -- Swapping the two finite sums puts both sides in the same row-pullback form.
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simp only [ReasLib.PowerFeatures.monomialKey, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  exact Finset.sum_comm

/-- A summable mixed Taylor series with live support
admits square comparisons with least rows and analytic finite-feature quotients. -/
private lemma existsLeastMixedTaylorComparisons {G O : Type*} [Fintype G] [Fintype O] {n : ℕ}
    {powers : G → Fin n → ℝ} (hPowers : ∀ g j, 0 ≤ powers g j) (hRows : ∀ g, powers g ≠ 0)
    (coeff : (G ⊕ O → ℕ) → ℝ) {ρ : G ⊕ O → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hSummable : Summable fun m ↦ |coeff m| * ∏ i, ρ i ^ m i)
    (hNonempty : ∃ (row : Fin n → ℝ) (v : O → ℕ),
      (∑' m : {m // ReasLib.PowerFeatures.monomialKey powers m = (row, v)}, coeff m.val) ≠ 0) :
    ∃ (B : Type) (_ : Finite B) (rays : B → Fin n → Fin n → ℝ),
      (∀ b j, 0 ≤ rays b j) ∧
      (∀ x : Fin n → ℝ, x ∈ Set.Icc 0 1 → ∃ (b : B) (y : Fin n → ℝ),
        y ∈ Set.Icc 0 1 ∧ ∀ i, (∏ j, y j ^ rays b j i) = x i) ∧
      ∀ b, ∃ (least : Fin n → ℝ) (a : ℕ) (rows : Fin a → Fin n → ℝ)
        (read : GeneralizedSemianalytic.MixedAxes (Fin a) O → ℝ),
        0 ≤ least ∧ (∀ i j, 0 ≤ rows i j) ∧
        (∀ x y, 0 ≤ x → (∀ i, |ReasLib.PowerFeatures.eval powers (fun l ↦ ∏ j, x j ^ rays b j l) y i| < ρ i) →
          AnalyticAt ℝ read (monomialFeatureLift rows (x, y)) ∧
          (∑' m, coeff m * ∏ i, ReasLib.PowerFeatures.eval powers (fun l ↦ ∏ j, x j ^ rays b j l) y i ^ m i) =
            (∏ j, x j ^ least j) * read (monomialFeatureLift rows (x, y))) ∧
        ∃ (direction : O → ℝ) (d : ℕ), analyticOrderAt
          (fun t : ℝ ↦ read (monomialFeatureLift rows (0, t • direction))) 0 = (d : ℕ∞) := by
  classical
  let key := ReasLib.PowerFeatures.monomialKey (O := O) powers
  let support := {row | ∃ v, (∑' m : {m // key m = (row, v)}, coeff m.val) ≠ 0}
  let row (u : G → ℕ) (j : Fin n) : ℝ := ∑ g, (u g : ℝ) * powers g j
  have hMono : Monotone row := fun _ _ h j ↦ Finset.sum_le_sum fun g _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h g)) (hPowers g j)
  have hRowPWO : (Set.univ : Set (G → ℕ)).IsPWO := Set.isPWO_univ_iff.mpr inferInstance
  have hSubset : support ⊆ row '' Set.univ := by
    rintro r ⟨v, hv⟩
    by_contra hn
    apply hv
    refine (tsum_congr ?_).trans tsum_zero
    intro m
    exact (hn ⟨fun g ↦ m.val (.inl g), Set.mem_univ _, congrArg Prod.fst m.property⟩).elim
  obtain ⟨B, hB, rays, hRays, hInjective, hLeast, hCover⟩ :=
    exists_monomial_cover_with_least ((hRowPWO.image_of_monotone hMono).mono hSubset) hNonempty
  refine ⟨B, hB, rays, hRays, hCover, fun b ↦ ?_⟩
  -- Transport the grouped support along the injective square row map.
  let pull (p : Fin n → ℝ) (j : Fin n) := ∑ i, p i * rays b j i
  let newPowers (g : G) := pull (powers g)
  let transport (p : (Fin n → ℝ) × (O → ℕ)) := (pull p.1, p.2)
  have hTransport : Function.Injective transport := by
    intro p p' h
    have hOrd : (transport p).2 = (transport p').2 := congrArg Prod.snd h
    exact Prod.ext (hInjective b (congrArg Prod.fst h)) hOrd
  have hNewKey : ReasLib.PowerFeatures.monomialKey (O := O) newPowers = transport ∘ key :=
    funext (mixedMonomialKey_comparison powers (rays b))
  obtain ⟨leading, hLeading, hMin⟩ := hLeast b
  obtain ⟨u, _, hu⟩ := hSubset hLeading
  obtain ⟨v, hv⟩ := hLeading
  have hPullPos (p : Fin n → ℝ) (hp : 0 ≤ p) : 0 ≤ pull p := fun j ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (hRays b j i)
  have hLeadingPos : 0 ≤ leading := hu ▸ fun j ↦
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (Nat.cast_nonneg _) (hPowers g j)
  have hPullZero : pull 0 = 0 := by
    funext j
    simp only [pull, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hNewRows (g) : newPowers g ≠ 0 := fun h ↦ hRows g (hInjective b (h.trans hPullZero.symm))
  have hZero (e : (Fin n → ℝ) × (O → ℕ)) (he : ¬ pull leading ≤ e.1) :
      (∑' m : {m // ReasLib.PowerFeatures.monomialKey newPowers m = e}, coeff m.val) = 0 := by
    rw [hNewKey]
    by_cases hr : e ∈ Set.range transport
    · obtain ⟨p, rfl⟩ := hr
      rw [groupedCoefficient_comp_injective key coeff hTransport]
      exact not_not.mp (fun h ↦ he (hMin p.1 ⟨p.2, h⟩))
    · refine (tsum_congr ?_).trans tsum_zero
      intro m
      exact (hr ⟨key m.val, m.property⟩).elim
  have hLive : (∑' m : {m // ReasLib.PowerFeatures.monomialKey newPowers m = (pull leading, v)}, coeff m.val) ≠ 0 := by
    rw [hNewKey]
    exact (groupedCoefficient_comp_injective key coeff hTransport (leading, v)).symm ▸ hv
  obtain ⟨a, rows, read, hRows', hAnalytic, hFactor, hOrder⟩ := existsAnalyticLeastMixedQuotient
    (fun g ↦ hPullPos _ (hPowers g)) hNewRows hρ coeff hSummable (pull leading)
    (hPullPos leading hLeadingPos) hZero hLive
  refine ⟨pull leading, a, rows, read, hPullPos leading hLeadingPos, hRows', ?_, hOrder⟩
  -- On the orthant the pulled feature values equal the old feature values at the image.
  intro x y hx hValid
  have hFeatures : ReasLib.PowerFeatures.eval powers (fun l ↦ ∏ j, x j ^ rays b j l) y =
      ReasLib.PowerFeatures.eval newPowers x y := by
    funext i
    cases i with
    | inl g => exact monomial_cone_substitution (hRays b) hx (hPowers g)
    | inr o => rfl
  rw [hFeatures] at hValid ⊢
  exact ⟨hAnalytic x y hValid, hFactor x y hx hValid⟩

/-- A relatively nonzero centered mixed germ has
analytic quotients after finitely many square monomial comparisons. -/
lemma exists_least_row_comparison_quotients {n k a : ℕ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (test : GeneralizedSemianalytic.MixedAxes (Fin a) (Fin k) → ℝ)
    (hTest : AnalyticAt ℝ test (monomialFeatureLift powers 0))
    (hNonzero : ¬ ∀ᶠ x : GeneralizedSemianalytic.MixedAxes (Fin n) (Fin k) in 𝓝 0, 0 ≤ x.1 →
      test (monomialFeatureLift powers x) = 0) :
    ∃ U : Set (GeneralizedSemianalytic.MixedAxes (Fin n) (Fin k)), IsOpen U ∧ 0 ∈ U ∧
      ∃ (B : Type) (_ : Finite B) (rays : B → Fin n → Fin n → ℝ),
        (∀ b j, 0 ≤ rays b j) ∧
        (∀ x : Fin n → ℝ, x ∈ Set.Icc 0 1 → ∃ (b : B) (y : Fin n → ℝ),
          y ∈ Set.Icc 0 1 ∧ ∀ i, (∏ j, y j ^ rays b j i) = x i) ∧
        ∀ b, ∃ (least : Fin n → ℝ) (count : ℕ) (rows : Fin count → Fin n → ℝ)
          (read : GeneralizedSemianalytic.MixedAxes (Fin count) (Fin k) → ℝ),
          0 ≤ least ∧ (∀ i j, 0 ≤ rows i j) ∧
          (∀ x : GeneralizedSemianalytic.MixedAxes (Fin n) (Fin k), 0 ≤ x.1 →
            monomialFeatureLift (fun i j ↦ rays b j i) x ∈ U →
            AnalyticAt ℝ read (monomialFeatureLift rows x) ∧
            test (monomialFeatureLift powers (monomialFeatureLift (fun i j ↦ rays b j i) x)) =
              (∏ j, x.1 j ^ least j) * read (monomialFeatureLift rows x)) ∧
          ∃ (direction : Fin k → ℝ) (order : ℕ), analyticOrderAt
            (fun t : ℝ ↦ read (monomialFeatureLift rows (mixedOrdinaryLine direction t))) 0 =
              (order : ℕ∞) := by
  classical
  -- Freeze the identically one features before expanding at the feature origin.
  let G := {i : Fin a // powers i ≠ 0}
  let rows (i : G) := powers i.val
  let restore (z : G ⊕ Fin k → ℝ) : GeneralizedSemianalytic.MixedAxes (Fin a) (Fin k) :=
    (fun i ↦ if hi : powers i ≠ 0 then z (.inl ⟨i, hi⟩) else 1, fun j ↦ z (.inr j))
  let features (x : GeneralizedSemianalytic.MixedAxes (Fin n) (Fin k)) := ReasLib.PowerFeatures.eval rows x.1 x.2
  have hRestore (z) : AnalyticAt ℝ restore z := by
    refine (AnalyticAt.pi fun i ↦ ?_).prod (AnalyticAt.pi fun j ↦ ?_)
    · by_cases hi : powers i ≠ 0
      · let j : G ⊕ Fin k := .inl ⟨i, hi⟩
        have hFormula : (fun w ↦ (restore w).1 i) = fun w ↦ w j := by
          funext w
          simp only [restore, dite_eq_left hi, j]
        rw [hFormula]
        exact (ContinuousLinearMap.proj j : (G ⊕ Fin k → ℝ) →L[ℝ] ℝ).analyticAt z
      · simpa only [restore, dite_eq_right hi] using (analyticAt_const (𝕜 := ℝ) (v := (1 : ℝ)))
    · exact ((ContinuousLinearMap.proj (Sum.inr j) : (G ⊕ Fin k → ℝ) →L[ℝ] ℝ).analyticAt z)
  have hRead (x : GeneralizedSemianalytic.MixedAxes (Fin n) (Fin k)) : restore (features x) = monomialFeatureLift powers x := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    by_cases hi : powers i ≠ 0
    · simp only [restore, features, ReasLib.PowerFeatures.eval, monomialFeatureLift, dite_eq_left hi,
        Sum.elim_inl, rows]
    · have hRow : powers i = 0 := not_not.mp hi
      have hRestoreRow : (restore (features x)).1 i = 1 := by
        simp only [restore, dite_eq_right hi]
      rw [hRestoreRow]
      simp only [monomialFeatureLift, hRow, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one]
  have hFeaturesZero : features 0 = 0 := by
    funext i
    cases i with
    | inl g =>
      have hPositive : ∃ j, 0 < rows g j := by
        by_contra! hNone
        exact g.property (funext fun j ↦ (hNone j).antisymm (hPowers g.val j))
      obtain ⟨j, hj⟩ := hPositive
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Real.zero_rpow hj.ne')
    | inr j => rfl
  have hAtCenter : restore 0 = monomialFeatureLift powers 0 := hFeaturesZero ▸ hRead 0
  obtain ⟨r, coeff, hr, hSum, hEval⟩ := ReasLib.MultiindexSeries.exists_summable_expansion
    (hTest.comp_of_eq (hRestore 0) hAtCenter)
  -- Take the physical preimage of the Taylor polydisc, then select a nonzero evaluation.
  let U := {x : GeneralizedSemianalytic.MixedAxes (Fin n) (Fin k) | ∀ i, |features x i| < r}
  have hContinuous : Continuous features := by
    refine continuous_pi fun i ↦ ?_
    cases i with
    | inl g =>
      exact (continuous_apply g).comp
        (continuous_fst.comp (continuous_monomialFeatureLift (fun i j ↦ hPowers i.val j)))
    | inr j => exact (continuous_apply j).comp continuous_snd
  have hOpen (i : G ⊕ Fin k) : IsOpen {x | |features x i| < r} :=
    isOpen_lt ((continuous_apply i).comp hContinuous).abs continuous_const
  have hU : IsOpen U := by
    have hEq : U = ⋂ i : G ⊕ Fin k, {x | |features x i| < r} := by
      ext x
      constructor
      · exact fun hx ↦ Set.mem_iInter.mpr fun i ↦ hx i
      · exact fun hx i ↦ Set.mem_iInter.mp hx i
    rw [hEq]
    exact isOpen_iInter_of_finite hOpen
  have hUZero : (0 : GeneralizedSemianalytic.MixedAxes (Fin n) (Fin k)) ∈ U := by
    intro i
    simpa only [hFeaturesZero, Pi.zero_apply, abs_zero] using hr
  have hWitness : ∃ x ∈ U, 0 ≤ x.1 ∧ test (monomialFeatureLift powers x) ≠ 0 := by
    by_contra! hAll
    have hNear : ∀ᶠ x in 𝓝 0, x ∈ U := hU.mem_nhds hUZero
    exact hNonzero (hNear.mono hAll)
  obtain ⟨x, hx, hPos, hNonzeroValue⟩ := hWitness
  have hTaylor (x) (hx : x ∈ U) : test (monomialFeatureLift powers x) =
      ∑' m, coeff m * ∏ i, features x i ^ m i :=
    (congrArg test (hRead x)).symm.trans (hEval (features x) hx)
  have hLive := existsLiveMixedTaylorRow (fun (i : G) j ↦ hPowers i.val j) coeff hSum hPos
    (fun i ↦ (hx i).le) ((hTaylor x hx) ▸ hNonzeroValue)
  obtain ⟨B, hB, rays, hRays, hCover, hQuotient⟩ := existsLeastMixedTaylorComparisons
    (fun (i : G) j ↦ hPowers i.val j) (fun i ↦ i.property) coeff (fun _ ↦ hr) hSum hLive
  refine ⟨U, hU, hUZero, B, hB, rays, hRays, hCover, fun b ↦ ?_⟩
  obtain ⟨least, count, powers', read, hLeast, hPowers', hQuotient', hOrder⟩ := hQuotient b
  refine ⟨least, count, powers', read, hLeast, hPowers', ?_, hOrder⟩
  intro x hx hValid
  obtain ⟨hAnalytic, hFactor⟩ := hQuotient' x.1 x.2 hx hValid
  exact ⟨hAnalytic, (hTaylor _ hValid).trans hFactor⟩

end GeneralizedSemianalytic
