/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InfiniteSum.WeightedFibers
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Multiindex power series on real polydiscs

Absolute summability at a positive polyradius makes a multiindex series
analytic throughout the corresponding open polydisc. Conversely, a real
analytic germ at the origin in finitely many coordinates admits an
absolutely summable multiindex expansion on a small polydisc.

When finitely many translated orthants cover the selected indices, the
corresponding subseries splits into a finite sum of monomials times
analytic functions, provided the shifted coefficient series are summable
at the polyradius. Translating the indices gives the factorization even
where some coordinates vanish.
-/

public section

open scoped BigOperators NNReal ENNReal

namespace ReasLib.MultiindexSeries

/-- The multiindices of one degree form a finite set. -/
private lemma finite_degree_fiber {I : Type*} [Fintype I] (degree : ℕ) :
    Finite {m : I → ℕ // ∑ i, m i = degree} := by
  classical
  -- Each exponent is at most the total degree, so the fiber embeds into a finite box.
  have bounded (m : {m : I → ℕ // ∑ i, m i = degree}) (i : I) : m.val i < degree + 1 := by
    have h := Finset.single_le_sum (f := m.val) (fun j _ ↦ Nat.zero_le (m.val j)) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (h.trans_eq m.property)
  refine Finite.of_injective (fun m i ↦ (⟨m.val i, bounded m i⟩ : Fin (degree + 1))) ?_
  intro left right equal
  exact Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun equal i))

/-- A natural monomial of total degree `degree` is the
diagonal of a continuous multilinear map with norm at most one. -/
private lemma exists_multilinear_monomial {I : Type*} [Fintype I] {m : I → ℕ} {degree : ℕ}
    (hDegree : ∑ i, m i = degree) :
    ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin degree ↦ I → ℝ) ℝ,
      ‖M‖ ≤ 1 ∧ ∀ x : I → ℝ, M (fun _ ↦ x) = ∏ i, x i ^ m i := by
  classical
  -- Allocate a slot to each copy of a coordinate in the monomial.
  let slots : Fin degree ≃ Σ i : I, Fin (m i) := Fintype.equivOfCardEq
    ((Fintype.card_fin degree).trans ((Fintype.card_sigma.trans
      ((Finset.sum_congr rfl fun i _ ↦ Fintype.card_fin (m i)).trans hDegree)).symm))
  let M := (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin degree) ℝ).compContinuousLinearMap
    (fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) (slots k).1)
  refine ⟨M, ?_, fun x ↦ ?_⟩
  · -- Every projection is contractive in the supremum norm.
    refine M.opNorm_le_bound zero_le_one (fun input ↦ ?_)
    simp only [M, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply,
      norm_prod, one_mul]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ norm_le_pi_norm (input k) _)
  · -- Reindex the diagonal product by coordinates and their multiplicities.
    simp only [M, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]
    rw [slots.prod_comp (fun slot ↦ x slot.1), Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Absolute summability of the coefficients gives a
multilinear power series on the open unit polydisc. -/
private lemma hasFPowerSeriesOnUnitPolydisc {I : Type*} [Fintype I] (a : (I → ℕ) → ℝ)
    (ha : Summable fun m ↦ |a m|) :
    ∃ series : FormalMultilinearSeries ℝ (I → ℝ) ℝ,
      HasFPowerSeriesOnBall (fun x ↦ ∑' m, a m * ∏ i, x i ^ m i) series 0 1 := by
  classical
  let degree (m : I → ℕ) := ∑ i, m i
  let block (n : ℕ) := {m // degree m = n}
  -- Use the same finite enumeration for the series blocks and the coefficient majorant.
  let enumeration (n : ℕ) : Fintype (block n) := @Fintype.ofFinite _ (finite_degree_fiber n)
  let indices (n : ℕ) := @Finset.univ (block n) (enumeration n)
  have hFiniteSum (n : ℕ) (f : block n → ℝ) :
      HasSum f (∑ m ∈ indices n, f m) :=
    @hasSum_fintype ℝ (block n) _ _ (enumeration n) f _ _
  choose M hNorm hDiag using
    fun (n : ℕ) (m : block n) ↦ exists_multilinear_monomial m.property
  let series : FormalMultilinearSeries ℝ (I → ℝ) ℝ := fun n ↦
    ∑ m ∈ indices n, a m.val • M n m
  let grouped := Equiv.sigmaFiberEquiv degree
  -- The sum of the norms of the degree blocks is bounded by the coefficient majorant.
  have hGroup := (summable_sigma_of_nonneg (f := fun b : Σ n, block n ↦ |a b.2.val|)
    (fun _ ↦ abs_nonneg _)).mp (grouped.summable_iff.mpr ha)
  have hMajorant : Summable fun n ↦ ∑ m ∈ indices n, |a m.val| :=
    hGroup.2.congr fun n ↦ (hFiniteSum n (fun m ↦ |a m.val|)).tsum_eq
  have hSeries : Summable fun n ↦ ‖series n‖ := hMajorant.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (by
    intro n
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hNorm n m))
  refine ⟨series, ⟨?_, zero_lt_one, ?_⟩⟩
  · simpa only [ENNReal.coe_one] using series.le_radius_of_summable_norm (r := 1)
      (by simpa only [NNReal.coe_one, one_pow, mul_one] using hSeries)
  · intro x hx
    have hSmall : ‖x‖ < 1 := by
      simpa only [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] using hx
    have hTerm : Summable fun m ↦ ‖a m * ∏ i, x i ^ m i‖ := by
      refine ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs (a m), norm_prod]
      refine mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) ?_)
      exact fun i _ ↦ norm_pow_le _ _ |>.trans (pow_le_one₀ (norm_nonneg _)
        ((norm_le_pi_norm x i).trans hSmall.le))
    -- Absolute convergence permits regrouping the evaluation by degree.
    let terms (m : I → ℕ) := a m * ∏ i, x i ^ m i
    have hSummable : Summable terms := hTerm.of_norm
    have hEval (n : ℕ) : series n (fun _ ↦ x) = ∑' m : block n, terms m.val := by
      rw [(hFiniteSum n (fun m ↦ terms m.val)).tsum_eq]
      simp only [series, sum_apply, smul_apply, smul_eq_mul, hDiag, terms]
    rw [zero_add]
    exact (hSummable.hasSum.tsum_fiberwise degree).congr_fun hEval

/-- A summably majorized multivariate power series is
analytic throughout the open polydisc of its positive polyradius. -/
lemma analyticOnNhd_of_summable {I : Type*} [Fintype I] {ρ : I → ℝ}
    (hρ : ∀ i, 0 < ρ i) (a : (I → ℕ) → ℝ)
    (ha : Summable fun m ↦ |a m| * ∏ i, ρ i ^ m i) :
    AnalyticOnNhd ℝ (fun x : I → ℝ ↦ ∑' m, a m * ∏ i, x i ^ m i) {x | ∀ i, |x i| < ρ i} := by
  -- Move the polyradius into the coefficients and rescale the argument to the unit ball.
  let b (m : I → ℕ) := a m * ∏ i, ρ i ^ m i
  let scale (x : I → ℝ) (i : I) := x i / ρ i
  have hb : Summable fun m ↦ |b m| := by
    refine ha.congr (fun m ↦ ?_)
    simp only [b, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hρ i).le _)]
  obtain ⟨series, hSeries⟩ := hasFPowerSeriesOnUnitPolydisc b hb
  intro x hx
  have hUnit : scale x ∈ Metric.eball (0 : I → ℝ) 1 := by
    simp only [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
    refine (pi_norm_lt_iff zero_lt_one).mpr (fun i ↦ ?_)
    simp only [Real.norm_eq_abs, scale, abs_div, abs_of_pos (hρ i), div_lt_iff₀ (hρ i), one_mul]
    exact hx i
  have hScale : AnalyticAt ℝ scale x := AnalyticAt.pi (fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).analyticAt x).div_const)
  have hComp := (hSeries.analyticOnNhd (scale x) hUnit).comp hScale
  refine hComp.congr (Filter.Eventually.of_forall (fun y ↦ tsum_congr fun m ↦ ?_))
  simp only [b, mul_assoc, ← Finset.prod_mul_distrib, scale]
  exact congrArg (a m * ·) (Finset.prod_congr rfl fun i _ ↦ by
    rw [← mul_pow, mul_div_cancel₀ _ (hρ i).ne'])

/-- Absolute summability at a polyradius
majorizes evaluations anywhere in the closed polydisc. -/
lemma summable_norm_eval {I : Type*} [Fintype I] {radius x : I → ℝ}
    (hx : ∀ i, |x i| ≤ radius i) {coeff : (I → ℕ) → ℝ}
    (hs : Summable fun m ↦ |coeff m| * ∏ i, radius i ^ m i) :
    Summable fun m ↦ ‖coeff m * ∏ i, x i ^ m i‖ := by
  -- Compare powers in each coordinate before taking the product.
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (coeff m), norm_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ?_) (abs_nonneg _)
  exact fun i _ ↦ (norm_pow_le _ _).trans (pow_le_pow_left₀ (abs_nonneg _) (hx i) _)

/-- Translating a summable multiindex subseries supported on
one orthant removes the corresponding monomial factor, even on zero faces. -/
lemma hasSum_orthant_factor {I : Type*} [Fintype I] (coeff : (I → ℕ) → ℝ)
    (shift : I → ℕ) (assigned : Set (I → ℕ)) (hAssigned : ∀ m ∈ assigned, shift ≤ m)
    (x : I → ℝ) (hs : Summable fun n ↦ assigned.indicator coeff (n + shift) * ∏ i, x i ^ n i) :
    HasSum (fun m ↦ assigned.indicator coeff m * ∏ i, x i ^ m i)
      ((∏ i, x i ^ shift i) * ∑' n, assigned.indicator coeff (n + shift) * ∏ i, x i ^ n i) := by
  classical
  let series (m : I → ℕ) := assigned.indicator coeff m * ∏ i, x i ^ m i
  -- On the orthant, subtraction is an inverse to translation.
  have hZero (m : I → ℕ) (hm : m ∉ Set.range (fun n ↦ n + shift)) : series m = 0 := by
    have hn : m ∉ assigned := fun ha ↦
      hm ⟨m - shift, funext fun i ↦ Nat.sub_add_cancel (hAssigned m ha i)⟩
    simp only [series, Set.indicator_of_notMem hn, zero_mul]
  refine ((add_left_injective shift).hasSum_iff hZero).mp ?_
  refine (hs.hasSum.mul_left (∏ i, x i ^ shift i)).congr_fun (fun n ↦ ?_)
  simp only [Function.comp_apply, series, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- A finite cover of admissible indices by Taylor
orthants gives a finite sum of monomials times analytic quotients. -/
lemma exists_finite_orthant_expansion {I : Type*} [Fintype I] {radius : I → ℝ}
    (hRadius : ∀ i, 0 < radius i) (coeff : (I → ℕ) → ℝ)
    (admissible : Set (I → ℕ)) (shifts : Finset (I → ℕ))
    (hCover : ∀ m ∈ admissible, ∃ s ∈ shifts, s ≤ m)
    (hShiftSum : ∀ s ∈ shifts, Summable fun m ↦ |coeff (m + s)| * ∏ i, radius i ^ m i) :
    ∃ quotient : (I → ℕ) → (I → ℝ) → ℝ,
      (∀ s ∈ shifts, AnalyticOnNhd ℝ (quotient s) {x | ∀ i, |x i| < radius i}) ∧
      ∀ x, (∀ i, |x i| < radius i) →
        (∑' m, admissible.indicator coeff m * ∏ i, x i ^ m i) =
          ∑ s ∈ shifts, (∏ i, x i ^ s i) * quotient s x := by
  classical
  -- Assign an admissible index to just one witnessing orthant, so overlaps do not double count.
  let select (m : I → ℕ) := if hm : m ∈ admissible then (hCover m hm).choose else 0
  have hSelect (m : I → ℕ) (hm : m ∈ admissible) : select m ∈ shifts ∧ select m ≤ m := by
    simpa only [select, dite_eq_left hm] using (hCover m hm).choose_spec
  let assigned (s : I → ℕ) := {m | m ∈ admissible ∧ select m = s}
  let shifted (s n : I → ℕ) := (assigned s).indicator coeff (n + s)
  let quotient (s : I → ℕ) (x : I → ℝ) := ∑' n, shifted s n * ∏ i, x i ^ n i
  have hSeries (s : I → ℕ) (hs : s ∈ shifts) :
      Summable fun n ↦ |shifted s n| * ∏ i, radius i ^ n i := by
    refine (hShiftSum s hs).of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hRadius i).le _)) (fun n ↦ ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hRadius i).le _)
    by_cases hn : n + s ∈ assigned s
    · simp only [shifted, Set.indicator_of_mem hn, le_rfl]
    · simpa only [shifted, Set.indicator_of_notMem hn, abs_zero] using abs_nonneg (coeff (n + s))
  refine ⟨quotient, fun s hs ↦ analyticOnNhd_of_summable hRadius _ (hSeries s hs), ?_⟩
  intro x hx
  let terms (s m : I → ℕ) := (assigned s).indicator coeff m * ∏ i, x i ^ m i
  have hPointwise (m : I → ℕ) :
      admissible.indicator coeff m * (∏ i, x i ^ m i) = ∑ s ∈ shifts, terms s m := by
    by_cases hm : m ∈ admissible
    · rw [Set.indicator_of_mem hm, Finset.sum_eq_single_of_mem (select m) (hSelect m hm).1]
      · simp only [terms, Set.indicator_of_mem (s := assigned (select m)) ⟨hm, rfl⟩]
      · intro s _ hne
        have hn : m ∉ assigned s := fun hh ↦ hne hh.2.symm
        simp only [terms, Set.indicator_of_notMem hn, zero_mul]
    · rw [Set.indicator_of_notMem hm, zero_mul]
      exact (Finset.sum_eq_zero (fun s _ ↦ by
        have hn : m ∉ assigned s := fun hh ↦ hm hh.1
        simp only [terms, Set.indicator_of_notMem hn, zero_mul])).symm
  -- Sum the disjoint masks and translate each summand on its own orthant.
  have hTerm (s : I → ℕ) (hs : s ∈ shifts) :
      HasSum (terms s) ((∏ i, x i ^ s i) * quotient s x) :=
    hasSum_orthant_factor coeff s (assigned s) (fun m hm ↦ hm.2 ▸ (hSelect m hm.1).2) x
      (summable_norm_eval (fun i ↦ (hx i).le) (hSeries s hs)).of_norm
  calc
    _ = ∑' m, ∑ s ∈ shifts, terms s m := tsum_congr hPointwise
    _ = ∑ s ∈ shifts, ∑' m, terms s m := Summable.tsum_finsetSum (fun s hs ↦ (hTerm s hs).summable)
    _ = _ := Finset.sum_congr rfl fun s hs ↦ (hTerm s hs).tsum_eq

/-- Products of coordinate evaluations regroup by the
multiplicity of each coordinate in the tuple. -/
private lemma prod_eq_monomial_of_tuple {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    (tuple : K → I) (x : I → ℝ) :
    (∏ k, x (tuple k)) = ∏ i, x i ^ (Finset.univ.filter fun k ↦ tuple k = i).card := by
  -- Each factor in a given fiber has the same value.
  rw [← Finset.prod_fiberwise' (Finset.univ : Finset K) tuple x]
  simp only [Finset.prod_const]

/-- Basis evaluations of all degrees converge absolutely
with a scalar weight whenever the cardinality-scaled weight fits the radius. -/
private lemma summable_weighted_tuple_coefficients {I : Type*} [Fintype I] [DecidableEq I]
    (series : FormalMultilinearSeries ℝ (I → ℝ) ℝ) {r : ℝ} (hr : 0 ≤ r)
    {R : ℝ≥0} (hR : (R : ℝ≥0∞) < series.radius) (hBound : (Fintype.card I : ℝ) * r ≤ R) :
    Summable fun a : Σ n : ℕ, Fin n → I ↦
      ‖series a.1 (fun k ↦ Pi.single (a.2 k) 1)‖ * r ^ a.1 := by
  -- Bound a whole degree by the number of tuples times the multilinear norm.
  refine (summable_sigma_of_nonneg (fun a ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr a.1))).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  refine (series.summable_norm_mul_pow hR).of_nonneg_of_le
    (fun n ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) (fun n ↦ ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin n → I, ‖series n‖ * r ^ n := Finset.sum_le_sum fun tuple _ ↦
      mul_le_mul_of_nonneg_right (by
        simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
          (series n).le_opNorm (fun k ↦ Pi.single (tuple k) 1)) (pow_nonneg hr n)
    _ = ‖series n‖ * ((Fintype.card I : ℝ) * r) ^ n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBound _) (norm_nonneg _)

/-- A finite-coordinate analytic germ has an absolutely
summable multiindex expansion on a sufficiently small open polydisc. -/
lemma exists_summable_expansion {I : Type*} [Fintype I]
    {f : (I → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ (r : ℝ) (a : (I → ℕ) → ℝ), 0 < r ∧
      (Summable fun m ↦ |a m| * ∏ i, r ^ m i) ∧
      ∀ x : I → ℝ, (∀ i, |x i| < r) → f x = ∑' m, a m * ∏ i, x i ^ m i := by
  classical
  obtain ⟨series, radius, hSeries⟩ := hf
  obtain ⟨R, hRpos, hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hSeries.r_pos
  have hRpos' : 0 < (R : ℝ) := by exact_mod_cast hRpos
  let r : ℝ := (R : ℝ) / ((Fintype.card I : ℝ) + 1)
  have hr : 0 < r := div_pos hRpos' (by positivity)
  have hrR : r ≤ R := div_le_self hRpos'.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hScaled : (Fintype.card I : ℝ) * r ≤ R := by
    dsimp only [r]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  let A := Σ n : ℕ, Fin n → I
  let key (a : A) (i : I) := (Finset.univ.filter fun k ↦ a.2 k = i).card
  let coeff (a : A) := series a.1 (fun k ↦ Pi.single (a.2 k) 1)
  let weight (x : I → ℝ) (m : I → ℕ) := ∏ i, x i ^ m i
  let grouped (m : I → ℕ) := ∑' a : {a : A // key a = m}, coeff a.val
  have hAbs := summable_weighted_tuple_coefficients series hr.le (hR.trans_le hSeries.r_le) hScaled
  -- The cardinality estimate gives a majorant at the radius and on its closed box.
  have hWeight (x : I → ℝ) (hx : ∀ i, |x i| ≤ r) :
      Summable fun a : A ↦ ‖coeff a * weight x (key a)‖ := by
    refine hAbs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
    have hProd : weight x (key a) = ∏ k, x (a.2 k) := (prod_eq_monomial_of_tuple a.2 x).symm
    rw [norm_mul, hProd, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      _ ≤ ∏ _ : Fin a.1, r := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun k _ ↦ hx (a.2 k))
      _ = r ^ a.1 := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨r, grouped, hr, ?_, fun x hx ↦ ?_⟩
  · refine (summable_norm_tsum_fiber_mul key coeff (weight fun _ ↦ r)
      (hWeight _ (fun _ ↦ (abs_of_pos hr).le))).congr (fun m ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg hr.le _)]
  · have hSmall : x ∈ Metric.eball (0 : I → ℝ) radius := by
      refine Metric.eball_subset_eball hR.le ?_
      rw [Metric.eball_coe, mem_ball_zero_iff]
      exact (pi_norm_lt_iff hRpos').mpr fun i ↦ (hx i).trans_le hrR
    have hSum := hWeight x fun i ↦ (hx i).le
    have hDegreeEval (n : ℕ) : series n (fun _ ↦ x) =
        ∑' tuple : Fin n → I, coeff ⟨n, tuple⟩ * weight x (key ⟨n, tuple⟩) := by
      -- Expand the diagonal on scaled basis vectors, and regroup the diagonal products.
      let v (i : I) : I → ℝ := x i • Pi.single i 1
      calc
        _ = series n (fun _ ↦ ∑ i, v i) := congrArg (fun y ↦ series n (fun _ ↦ y)) (pi_eq_sum_univ' x)
        _ = ∑ tuple : Fin n → I, series n (fun k ↦ v (tuple k)) :=
          (series n).toMultilinearMap.map_sum (fun (_ : Fin n) ↦ v)
        _ = _ := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl (fun tuple _ ↦ ?_)
          rw [(series n).map_smul_univ (fun k ↦ x (tuple k)) (fun k ↦ Pi.single (tuple k) 1),
            smul_eq_mul, prod_eq_monomial_of_tuple tuple x, mul_comm]
    calc
      f x = ∑' n, series n (fun _ ↦ x) := by
        simpa only [sub_zero] using (hSeries.hasSum_sub hSmall).tsum_eq.symm
      _ = ∑' a : A, coeff a * weight x (key a) :=
        (tsum_congr hDegreeEval).trans (hSum.of_norm.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)).symm
      _ = _ := (tsum_tsum_fiber_mul key coeff _ hSum.of_norm).symm

end ReasLib.MultiindexSeries
