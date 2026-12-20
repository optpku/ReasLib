/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Centered vertical Taylor expansions

An analytic function on a real Banach space times the real line, with finite
positive order on the vertical line at the origin, admits a translated
vertical expansion. An analytic shift of the vertical coordinate removes the
coefficient one degree below that order. The lower coefficients vanish at the
base origin, and the leading power has a nonvanishing analytic factor there.
-/

public section

open scoped BigOperators Topology

/-- The rising factorial majorizes the absolute falling
factorial for a nonnegative real argument. -/
private lemma absDescPochhammerLeAsc {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    |(descPochhammer ℝ n).eval a| ≤ (ascPochhammer ℝ n).eval a := by
  -- Compare the corresponding factors at each order.
  induction n with
  | zero => simp only [descPochhammer_zero, ascPochhammer_zero, Polynomial.eval_one, abs_one, le_refl]
  | succ n ih =>
    rw [descPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hFactor : |a - (n : ℝ)| ≤ a + n := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      exact abs_le.mpr ⟨neg_le_sub_iff_le_add.mpr (by linarith), by linarith⟩
    exact mul_le_mul ih hFactor (abs_nonneg _) ((abs_nonneg _).trans ih)

/-- The binomial series of a nonnegative real exponent
is absolutely majorized on `0 ≤ q < 1` by the series for `(1 - q) ^ (-a)`. -/
private lemma binomialAbsoluteMajorant {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hqr : q < 1) :
    Summable (fun n : ℕ ↦ |Ring.choose a n| * q ^ n) ∧
      (∑' n : ℕ, |Ring.choose a n| * q ^ n) ≤ 1 / (1 - q) ^ a := by
  have hBall : q ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hq]
    exact ENNReal.ofReal_lt_one.mpr hqr
  have hSum : HasSum (fun n : ℕ ↦ Ring.choose (a + n - 1) n * q ^ n) (1 / (1 - q) ^ a) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
      (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum hBall
  -- Divide the falling/rising factorial comparison by the positive factorial.
  have hCoe (n : ℕ) : |Ring.choose a n| ≤ Ring.choose (a + n - 1) n := by
    have hFac : 0 ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hRising : a + n - 1 - n + 1 = a := by ring
    simp only [Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval, hRising, abs_mul, abs_of_nonneg hFac]
    rw [← descPochhammer_eval_eq_ascPochhammer]
    exact mul_le_mul_of_nonneg_left (absDescPochhammerLeAsc ha n) hFac
  have hNonneg (n : ℕ) : 0 ≤ |Ring.choose a n| * q ^ n :=
    mul_nonneg (abs_nonneg _) (pow_nonneg hq _)
  have hLe (n : ℕ) := mul_le_mul_of_nonneg_right (hCoe n) (pow_nonneg hq n)
  have hAbs := hSum.summable.of_nonneg_of_le hNonneg hLe
  exact ⟨hAbs, hSum.tsum_eq ▸ hAbs.tsum_le_tsum hLe hSum.summable⟩

/-- Translating a positive base `c` to `c * (1 + q)`
uses an ordinary binomial expansion on `|q| < 1`. -/
private lemma hasSumRecenteredRealPower {c q : ℝ} (hc : 0 < c) (hq : |q| < 1) (a : ℝ) :
    HasSum (fun n : ℕ ↦ c ^ a * (Ring.choose a n * q ^ n)) ((c * (1 + q)) ^ a) := by
  have hBall : q ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.mpr hq
  have hSum : HasSum (fun n : ℕ ↦ Ring.choose a n * q ^ n) ((1 + q) ^ a) := by
    simpa only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
      using (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hBall
  -- Factor out the power of the positive center.
  have hPos : 0 ≤ 1 + q := by linarith [(abs_lt.mp hq).1]
  rw [Real.mul_rpow hc.le hPos]
  exact hSum.mul_left _

/-- One positive coordinate of an absolutely convergent
series can be recentered and summed in ordinary binomial order inside the
majorant radius. Other coordinates may be absorbed into `coeff`. -/
private lemma recenterPositiveCoordinate {I : Type*} {coeff exponent : I → ℝ}
    {c radius q : ℝ} (hc : 0 < c) (hq : |q| < 1) (hSlack : c / (1 - |q|) ≤ radius)
    (hExponent : ∀ i, 0 ≤ exponent i) (hOld : Summable fun i ↦ |coeff i| * radius ^ exponent i) :
    let term (i : I) (n : ℕ) := coeff i * (c ^ exponent i * (Ring.choose (exponent i) n * q ^ n))
    Summable (fun v : I × ℕ ↦ |term v.1 v.2|) ∧
      (∑' n, ∑' i, term i n) = ∑' i, coeff i * (c * (1 + q)) ^ exponent i := by
  dsimp only
  let term (i : I) (n : ℕ) := coeff i * (c ^ exponent i * (Ring.choose (exponent i) n * q ^ n))
  let absTerm (v : I × ℕ) := |term v.1 v.2|
  have absTerm_eq (i : I) (n : ℕ) : absTerm (i, n) =
      (|coeff i| * c ^ exponent i) * (|Ring.choose (exponent i) n| * |q| ^ n) := by
    -- The center power is positive, so only the coefficient and binomial sign contribute.
    simp only [absTerm, term, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc.le _), abs_pow, mul_assoc]
  -- Summing each absolute row preserves the old radius bound by the binomial majorant.
  have hRow (i : I) := binomialAbsoluteMajorant (hExponent i) (abs_nonneg q) hq
  have hRowSum (i : I) : Summable (fun n ↦ absTerm (i, n)) := by
    simpa only [absTerm_eq] using (hRow i).1.mul_left (|coeff i| * c ^ exponent i)
  have hRowBound (i : I) : (∑' n, absTerm (i, n)) ≤ |coeff i| * radius ^ exponent i := by
    simp only [absTerm_eq, tsum_mul_left]
    calc
      _ ≤ (|coeff i| * c ^ exponent i) * (1 / (1 - |q|) ^ exponent i) :=
        mul_le_mul_of_nonneg_left (hRow i).2 (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hc.le _))
      _ = |coeff i| * (c / (1 - |q|)) ^ exponent i := by
        rw [Real.div_rpow hc.le (sub_pos.mpr hq).le]
        simp only [div_eq_mul_inv, one_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hc.le (sub_pos.mpr hq).le) hSlack (hExponent i)) (abs_nonneg _)
  have hAbs : Summable absTerm := (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mpr
    ⟨hRowSum, hOld.of_nonneg_of_le (fun _ ↦ tsum_nonneg (fun _ ↦ abs_nonneg _)) hRowBound⟩
  have hTerms : Summable (Function.uncurry term) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, absTerm, Function.uncurry] using hAbs
  -- Absolute summability permits the two orders of summation to be exchanged.
  refine ⟨hAbs, hTerms.tsum_comm.trans (tsum_congr fun i ↦ ?_)⟩
  exact ((hasSumRecenteredRealPower hc hq (exponent i)).mul_left (coeff i)).tsum_eq

/-- A triangular linear map which fixes the first component
and has nonzero scalar derivative in the second component is bijective. -/
private lemma bijectiveTriangularDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (derivative : E × ℝ →L[ℝ] ℝ) (hnz : derivative (0, 1) ≠ 0) :
    Function.Bijective ((ContinuousLinearMap.fst ℝ E ℝ).prod derivative) := by
  -- Decompose the scalar component into a parameter term and a scalar multiple.
  have hSplit (param : E) (value : ℝ) :
      derivative (param, value) = derivative (param, 0) + value * derivative (0, 1) := by
    have hPair : (param, value) = (param, 0) + value • ((0, 1) : E × ℝ) := by
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add]
    conv_lhs => rw [hPair]
    rw [map_add, map_smul, smul_eq_mul]
  constructor
  · rintro ⟨param, value⟩ ⟨param', value'⟩ hEq
    have hParam : param = param' := congrArg Prod.fst hEq
    subst param'
    have hValue : derivative (param, value) = derivative (param, value') := congrArg Prod.snd hEq
    rw [hSplit param value, hSplit param value'] at hValue
    exact congrArg (Prod.mk param) (mul_right_cancel₀ hnz (add_left_cancel hValue))
  · rintro ⟨param, value⟩
    refine ⟨(param, (value - derivative (param, 0)) / derivative (0, 1)), Prod.ext rfl ?_⟩
    calc
      derivative (param, (value - derivative (param, 0)) / derivative (0, 1)) =
          derivative (param, 0) + ((value - derivative (param, 0)) / derivative (0, 1)) *
            derivative (0, 1) := hSplit ..
      _ = value := by rw [div_mul_cancel₀ _ hnz, add_comm, sub_add_cancel]

/-- An analytic scalar equation with nonzero vertical
derivative has an analytic solution germ over the parameter space. -/
private lemma existsAnalyticImplicitGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {equation : E × ℝ → ℝ}
    (ha : AnalyticAt ℝ equation 0) (hzero : equation 0 = 0)
    (hnz : fderiv ℝ equation 0 (0, 1) ≠ 0) :
    ∃ solution : E → ℝ, AnalyticAt ℝ solution 0 ∧ solution 0 = 0 ∧
      ∀ᶠ param in 𝓝 0, equation (param, solution param) = 0 := by
  -- Invert the analytic map which replaces the unknown by the equation value.
  let triangular : E × ℝ → E × ℝ := fun pair ↦ (pair.1, equation pair)
  let derivative := (ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ equation 0)
  have hBijective := bijectiveTriangularDerivative _ hnz
  let derivativeEquiv := ContinuousLinearEquiv.ofBijective derivative
    (LinearMap.ker_eq_bot.mpr hBijective.1) (LinearMap.range_eq_top.mpr hBijective.2)
  have hCoerce : (derivativeEquiv : E × ℝ →L[ℝ] E × ℝ) = derivative :=
    ContinuousLinearEquiv.coe_ofBijective ..
  have hStrict : HasStrictFDerivAt triangular (derivativeEquiv : E × ℝ →L[ℝ] E × ℝ) 0 := by
    rw [hCoerce]
    exact (ContinuousLinearMap.fst ℝ E ℝ).hasStrictFDerivAt.prodMk ha.hasStrictFDerivAt
  let invChart := hStrict.toOpenPartialHomeomorph triangular
  have hTriZero : triangular 0 = 0 := Prod.ext rfl hzero
  have hInvAnalytic : AnalyticAt ℝ invChart.symm (triangular 0) :=
    invChart.analyticAt_symm' hStrict.mem_toOpenPartialHomeomorph_source
      (analyticAt_fst.prod ha) hStrict.hasFDerivAt.fderiv
  rw [hTriZero] at hInvAnalytic
  let onAxis : E →L[ℝ] E × ℝ := (ContinuousLinearMap.id ℝ E).prod 0
  have hOnAxis (param : E) : onAxis param = (param, 0) := rfl
  have hAnalytic : AnalyticAt ℝ (fun param ↦ (invChart.symm (onAxis param)).2) 0 :=
    analyticAt_snd.comp (hInvAnalytic.comp_of_eq (onAxis.analyticAt 0) onAxis.map_zero)
  have hInvZero : invChart.symm (triangular 0) = 0 := hStrict.localInverse_apply_image
  rw [hTriZero] at hInvZero
  refine ⟨_, hAnalytic, congrArg Prod.snd hInvZero, ?_⟩
  -- Both components of the inverse identity are needed: the parameter stays fixed.
  have hRight : ∀ᶠ pair in 𝓝 0, triangular (invChart.symm pair) = pair :=
    hTriZero ▸ hStrict.eventually_right_inverse
  filter_upwards [onAxis.continuous.continuousAt.eventually hRight] with param hParam
  have hFirst : (invChart.symm (onAxis param)).1 = param := congrArg Prod.fst hParam
  have hSecond : equation (invChart.symm (onAxis param)) = 0 := congrArg Prod.snd hParam
  have hPair : (param, (invChart.symm (onAxis param)).2) = invChart.symm (onAxis param) :=
    Prod.ext hFirst.symm rfl
  exact (congrArg equation hPair).trans hSecond

/-- The iterated derivatives of the vertical slices
vary analytically in both coordinates of an analytic germ. -/
private lemma analyticAtVerticalDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {z : E × ℝ} (hF : AnalyticAt ℝ F z) (degree : ℕ) :
    AnalyticAt ℝ (fun q : E × ℝ ↦ iteratedDeriv degree (fun t ↦ F (q.1, t)) q.2) z := by
  induction degree with
  | zero => simpa only [iteratedDeriv_zero, Prod.mk.eta] using hF
  | succ degree ih =>
    let vertical : E × ℝ → ℝ := fun q ↦ iteratedDeriv degree (fun t ↦ F (q.1, t)) q.2
    have hVertical : AnalyticAt ℝ vertical z := ih
    have hAnalytic : AnalyticAt ℝ (fun q ↦ fderiv ℝ vertical q (0, 1)) z :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).analyticAt _).comp hVertical.fderiv
    -- The directional derivative in the second coordinate is the slice derivative.
    refine hAnalytic.congr ?_
    filter_upwards [hVertical.eventually_analyticAt] with q hq
    have hDeriv : deriv (fun t ↦ vertical (q.1, t)) q.2 = fderiv ℝ vertical q (0, 1) :=
      (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) Prod.mk.eta.symm).deriv
    rw [iteratedDeriv_succ]
    exact hDeriv.symm

/-- A germ of positive vertical order can be translated
analytically so that its next-to-leading vertical derivative vanishes along
the translated base. The order of the central slice is unchanged. -/
private lemma existsCenteredVerticalTranslation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × ℝ → ℝ} (hF : AnalyticAt ℝ F 0) {degree : ℕ}
    (hOrder : analyticOrderAt (fun t : ℝ ↦ F (0, t)) 0 = ((degree + 1 : ℕ) : ℕ∞)) :
    ∃ shift : E → ℝ, AnalyticAt ℝ shift 0 ∧ shift 0 = 0 ∧
      AnalyticAt ℝ (fun z : E × ℝ ↦ F (z.1, shift z.1 + z.2)) 0 ∧
      (∀ᶠ a in 𝓝 0, iteratedDeriv degree (fun t ↦ F (a, shift a + t)) 0 = 0) ∧
      (∀ i < degree + 1, iteratedDeriv i (fun t : ℝ ↦ F (0, t)) 0 = 0) ∧
      iteratedDeriv (degree + 1) (fun t : ℝ ↦ F (0, t)) 0 ≠ 0 := by
  let axis : ℝ → E × ℝ := fun t ↦ (0, t)
  have hAxis : AnalyticAt ℝ axis 0 := analyticAt_const.prod analyticAt_id
  have hSlice : AnalyticAt ℝ (fun t : ℝ ↦ F (0, t)) 0 := hF.comp_of_eq hAxis rfl
  obtain ⟨hLower, hLeading⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hSlice).mp hOrder
  let equation : E × ℝ → ℝ := fun q ↦ iteratedDeriv degree (fun t ↦ F (q.1, t)) q.2
  have hEq : AnalyticAt ℝ equation 0 := analyticAtVerticalDeriv hF degree
  have hEqZero : equation 0 = 0 := hLower degree (Nat.lt_succ_self _)
  have hDerivEq : deriv (fun t : ℝ ↦ equation (0, t)) 0 = fderiv ℝ equation 0 (0, 1) :=
    (hEq.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0 : ℝ) (0 : E)).prodMk (hasDerivAt_id 0)) rfl).deriv
  -- The first nonzero slice derivative is the nondegeneracy for the implicit graph.
  have hNonzero : fderiv ℝ equation 0 (0, 1) ≠ 0 := by
    rw [← hDerivEq]
    rw [iteratedDeriv_succ] at hLeading
    exact hLeading
  obtain ⟨shift, hShift, hShiftZero, hGraph⟩ := existsAnalyticImplicitGraph hEq hEqZero hNonzero
  have hShiftFst : AnalyticAt ℝ (fun z : E × ℝ ↦ shift z.1) 0 :=
    hShift.comp_of_eq analyticAt_fst rfl
  have hTranslation : AnalyticAt ℝ (fun z : E × ℝ ↦ (z.1, shift z.1 + z.2)) 0 :=
    analyticAt_fst.prod (hShiftFst.add analyticAt_snd)
  have hTranslationZero : ((0 : E), shift 0 + 0) = (0 : E × ℝ) := by rw [hShiftZero, add_zero, Prod.mk_zero_zero]
  refine ⟨shift, hShift, hShiftZero, hF.comp_of_eq hTranslation hTranslationZero, ?_, hLower, hLeading⟩
  -- Shifting commutes with slice differentiation, so the graph kills the coefficient locally.
  filter_upwards [hGraph] with a ha
  simpa only [iteratedDeriv_comp_const_add degree (fun t ↦ F (a, t)) (shift a), add_zero] using
    (ha : iteratedDeriv degree (fun t ↦ F (a, t)) (shift a) = 0)

/-- Projection onto the zero section of the vertical variable. -/
private def verticalZeroSection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod 0

/-- The zero-section projection has operator norm at most one. -/
private lemma norm_verticalZeroSection_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖verticalZeroSection E‖ ≤ 1 := by
  -- The product norm is the maximum of the component norms.
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun point ↦ ?_
  change ‖(point.1, (0 : ℝ))‖ ≤ 1 * ‖point‖
  simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg point.1), one_mul] using
    (le_max_left ‖point.1‖ ‖point.2‖)

/-- The multilinear coefficient of the vertical divided
difference telescopes across the slots of the original coefficient. -/
private noncomputable def verticalDifferenceCoeff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (coeff : E × ℝ [×(n + 1)]→L[ℝ] ℝ) : E × ℝ [×n]→L[ℝ] ℝ :=
  ∑ slot : Fin (n + 1), (coeff.curryMid slot (0, 1)).compContinuousLinearMap
    (fun j ↦ if (slot.succAbove j).val < slot.val then ContinuousLinearMap.id ℝ (E × ℝ)
      else verticalZeroSection E)

/-- The vertical difference coefficient grows by at
most one factor for each slot. -/
private lemma norm_verticalDifferenceCoeff_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (coeff : E × ℝ [×(n + 1)]→L[ℝ] ℝ) :
    ‖verticalDifferenceCoeff coeff‖ ≤ (n + 1 : ℝ) * ‖coeff‖ := by
  let input (slot : Fin (n + 1)) (j : Fin n) :=
    if (slot.succAbove j).val < slot.val then ContinuousLinearMap.id ℝ (E × ℝ)
      else verticalZeroSection E
  have hInput (slot : Fin (n + 1)) (j : Fin n) : ‖input slot j‖ ≤ 1 := by
    unfold input
    split
    · exact ContinuousLinearMap.norm_id_le
    · exact norm_verticalZeroSection_le E
  have hAxis : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
  have hPartial (slot : Fin (n + 1)) : ‖coeff.curryMid slot (0, 1)‖ ≤ ‖coeff‖ := by
    simpa only [ContinuousMultilinearMap.norm_curryMid, hAxis, mul_one] using
      (coeff.curryMid slot).le_opNorm ((0 : E), (1 : ℝ))
  -- Each previous slot is left unchanged and each later slot is projected contractively.
  have hTerm (slot : Fin (n + 1)) :
      ‖(coeff.curryMid slot (0, 1)).compContinuousLinearMap (input slot)‖ ≤ ‖coeff‖ := calc
    _ ≤ ‖coeff.curryMid slot (0, 1)‖ * ∏ j, ‖input slot j‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖coeff‖ := by
      have hProd : (∏ j, ‖input slot j‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hInput slot j)
      exact (mul_le_mul_of_nonneg_left hProd (norm_nonneg _)).trans
        ((mul_one _).le.trans (hPartial slot))
  unfold verticalDifferenceCoeff
  have hCardSum : (∑ _ : Fin (n + 1), ‖coeff‖) = (n + 1 : ℝ) * ‖coeff‖ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hTerm i).trans_eq hCardSum)

/-- Evaluating the vertical difference coefficient and
multiplying by the vertical coordinate recovers the difference of diagonal evaluations. -/
private lemma verticalDifferenceCoeff_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (coeff : E × ℝ [×(n + 1)]→L[ℝ] ℝ) (point : E × ℝ) :
    point.2 * verticalDifferenceCoeff coeff (fun _ ↦ point) =
      coeff (fun _ ↦ point) - coeff (fun _ ↦ verticalZeroSection E point) := by
  let base := verticalZeroSection E point
  let stage (length : ℕ) (j : Fin (n + 1)) := if j.val < length then point else base
  let rest (slot : Fin (n + 1)) (j : Fin n) := stage slot.val (slot.succAbove j)
  have hStep (slot : Fin (n + 1)) :
      slot.insertNth point (rest slot) = stage (slot.val + 1) ∧
      slot.insertNth base (rest slot) = stage slot.val := by
    constructor
    · funext index
      induction index using slot.succAboveCases with
      | x => simp only [Fin.insertNth_apply_same, stage, Nat.lt_succ_self, ite_true]
      | p j =>
        have hne : (slot.succAbove j).val ≠ slot.val := fun h ↦ slot.succAbove_ne j (Fin.ext h)
        have hIff : (slot.succAbove j).val < slot.val + 1 ↔ (slot.succAbove j).val < slot.val := by omega
        simp only [Fin.insertNth_apply_succAbove, rest, stage, hIff]
    · funext index
      induction index using slot.succAboveCases with
      | x => simp only [Fin.insertNth_apply_same, stage, lt_irrefl, ite_false]
      | p j => exact Fin.insertNth_apply_succAbove _ _ _ _
  have hVertical : point = base + point.2 • ((0 : E), (1 : ℝ)) := by
    change point = (point.1, 0) + point.2 • ((0 : E), (1 : ℝ))
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul, mul_one, add_zero, zero_add, Prod.mk.eta]
  have hDiff (slot : Fin (n + 1)) :
      point.2 * (coeff.curryMid slot (0, 1)) (rest slot) =
        coeff (stage (slot.val + 1)) - coeff (stage slot.val) := by
    rw [← (hStep slot).1, ← (hStep slot).2, ContinuousMultilinearMap.curryMid_apply]
    conv_rhs => rw [hVertical]
    change point.2 * coeff.toMultilinearMap (slot.insertNth (0, 1) (rest slot)) =
      coeff.toMultilinearMap (slot.insertNth (base + point.2 • (0, 1)) (rest slot)) -
        coeff.toMultilinearMap (slot.insertNth base (rest slot))
    rw [coeff.toMultilinearMap.map_insertNth_add, coeff.toMultilinearMap.map_insertNth_smul]
    simp only [RingHom.id_apply, smul_eq_mul, add_sub_cancel_left]
  have hTerm (slot : Fin (n + 1)) :
      (fun j ↦ (if (slot.succAbove j).val < slot.val then ContinuousLinearMap.id ℝ (E × ℝ)
        else verticalZeroSection E) point) = rest slot := by
    funext j
    simp only [rest, stage]
    split
    · rfl
    · rfl
  -- Sum successive differences from the all-projected to the all-original tuple.
  have hEnd : stage (n + 1) = fun _ ↦ point := funext fun j ↦ ite_eq_left j.isLt
  have hStart : stage 0 = fun _ ↦ base := funext fun _ ↦ ite_eq_right (Nat.not_lt_zero _)
  simp only [verticalDifferenceCoeff, sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, Finset.mul_sum, hTerm, hDiff]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ coeff (stage (k + 1)) - coeff (stage k)),
    Finset.sum_range_sub (fun k ↦ coeff (stage k)), hEnd, hStart]

/-- An analytic germ minus its restriction to the
zero section is the vertical coordinate times a jointly analytic germ. -/
private lemma existsAnalyticVerticalDividedDifference {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → ℝ} (hF : AnalyticAt ℝ F 0) :
    ∃ G : E × ℝ → ℝ, AnalyticAt ℝ G 0 ∧
      ∀ᶠ point in 𝓝 (0 : E × ℝ), F point = F (point.1, 0) + point.2 * G point := by
  obtain ⟨p, radius, hp⟩ := hF
  obtain ⟨r, hr, hRadius⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let small : NNReal := r / 2
  have hrPos : 0 < r := ENNReal.coe_pos.mp hr
  have hSmallPos : 0 < small := div_pos hrPos two_pos
  have hSmallLe : small ≤ r := half_le_self (zero_le : 0 ≤ r)
  have hrReal : 0 < (r : ℝ) := NNReal.coe_pos.mpr hrPos
  have hIn : (r : ENNReal) < p.radius := hRadius.trans_le hp.r_le
  let q : FormalMultilinearSeries ℝ (E × ℝ) ℝ := fun n ↦ verticalDifferenceCoeff (p (n + 1))
  -- The extra factor `n + 1` in the coefficient bound is absorbed by halving the radius.
  have hShift : Summable (fun n : ℕ ↦ ‖p (n + 1)‖ * (r : ℝ) ^ n) := by
    have hSummable := (summable_nat_add_iff 1).mpr (p.summable_norm_mul_pow hIn)
    refine (hSummable.mul_right (r : ℝ)⁻¹).congr fun n ↦ ?_
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hrReal.ne', mul_one]
  have hScalar (n : ℕ) : (n + 1 : ℝ) * (small : ℝ) ^ n ≤ (r : ℝ) ^ n := by
    have hNat : n + 1 ≤ 2 ^ n := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_le_two_pow n 1
    have hReal : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hNat
    calc
      _ ≤ (2 : ℝ) ^ n * (small : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hReal (pow_nonneg small.coe_nonneg _)
      _ = (r : ℝ) ^ n := by
        rw [← mul_pow]
        have hDouble : 2 * (small : ℝ) = (r : ℝ) := by
          simp only [small, NNReal.coe_div, NNReal.coe_ofNat]
          ring
        rw [hDouble]
  have hQBound (n : ℕ) : ‖q n‖ * (small : ℝ) ^ n ≤ ‖p (n + 1)‖ * (r : ℝ) ^ n := calc
    _ ≤ ((n + 1 : ℝ) * ‖p (n + 1)‖) * (small : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (norm_verticalDifferenceCoeff_le _) (pow_nonneg small.coe_nonneg _)
    _ = ‖p (n + 1)‖ * ((n + 1 : ℝ) * (small : ℝ) ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hScalar n) (norm_nonneg _)
  have hQ : (small : ENNReal) ≤ q.radius := q.le_radius_of_summable
    (hShift.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg small.coe_nonneg _)) hQBound)
  have hSmall : 0 < (small : ENNReal) := ENNReal.coe_pos.mpr hSmallPos
  have hAnalytic : AnalyticAt ℝ q.sum 0 := by
    refine ⟨q, small, hQ, hSmall, ?_⟩
    intro x hx
    simpa only [zero_add] using q.hasSum (Metric.eball_subset_eball hQ hx)
  refine ⟨q.sum, hAnalytic, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : E × ℝ) hSmall] with point hPoint
  have hPointRadius : point ∈ Metric.eball (0 : E × ℝ) radius :=
    Metric.eball_subset_eball ((ENNReal.coe_le_coe.mpr hSmallLe).trans hRadius.le) hPoint
  let base := verticalZeroSection E point
  have hBaseNorm : ‖base‖₊ ≤ ‖point‖₊ := by
    apply NNReal.coe_le_coe.mp
    exact ((verticalZeroSection E).le_opNorm point).trans
      ((mul_le_mul_of_nonneg_right (norm_verticalZeroSection_le E) (norm_nonneg point)).trans_eq (one_mul _))
  have hBaseRadius : base ∈ Metric.eball (0 : E × ℝ) radius :=
    mem_eball_zero_iff.mpr ((ENNReal.coe_le_coe.mpr hBaseNorm).trans_lt
      (mem_eball_zero_iff.mp hPointRadius))
  -- Shift the difference series by one since its constant terms cancel.
  have hPointSum : HasSum (fun n ↦ p n fun _ ↦ point) (F point) := by
    simpa only [zero_add] using hp.hasSum hPointRadius
  have hBaseSum : HasSum (fun n ↦ p n fun _ ↦ base) (F base) := by
    simpa only [zero_add] using hp.hasSum hBaseRadius
  have hConst : p 0 (fun _ ↦ point) - p 0 (fun _ ↦ base) = 0 :=
    sub_eq_zero.mpr (congrArg (p 0) (Subsingleton.elim _ _))
  have hShiftSum : HasSum (fun n ↦ p (n + 1) (fun _ ↦ point) - p (n + 1) (fun _ ↦ base))
      (F point - F base) := by
    simpa only [Finset.sum_range_one, hConst, sub_zero] using
      (hasSum_nat_add_iff' 1).mpr (hPointSum.sub hBaseSum)
  have hDivSum : HasSum (fun n ↦ point.2 * q n (fun _ ↦ point)) (point.2 * q.sum point) :=
    (q.hasSum (Metric.eball_subset_eball hQ hPoint)).mul_left point.2
  have hTerms : (fun n ↦ point.2 * q n (fun _ ↦ point)) =
      fun n ↦ p (n + 1) (fun _ ↦ point) - p (n + 1) (fun _ ↦ base) :=
    funext fun n ↦ verticalDifferenceCoeff_mul (p (n + 1)) point
  rw [hTerms] at hDivSum
  change F point = F base + point.2 * q.sum point
  exact sub_eq_iff_eq_add'.mp (hDivSum.unique hShiftSum).symm

/-- Dividing a scalar germ minus its constant term by
the parameter shifts its normalized Taylor coefficients down by one. -/
private lemma taylorCoeffOfVerticalDivision {f g : ℝ → ℝ} {c : ℝ}
    (hg : AnalyticAt ℝ g 0) (hEq : f =ᶠ[𝓝 0] fun t ↦ c + t * g t) (n : ℕ) :
    iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℝ) = iteratedDeriv n g 0 / (n.factorial : ℝ) := by
  -- In the Leibniz expansion only the first derivative of the parameter survives at zero.
  have hMul : iteratedDeriv (n + 1) (fun t ↦ t * g t) 0 =
      (n + 1 : ℝ) * iteratedDeriv n g 0 := by
    have hId : ContDiffAt ℝ (n + 1 : ℕ) (fun t : ℝ ↦ t) 0 := contDiffAt_id
    rw [iteratedDeriv_fun_mul hId hg.contDiffAt]
    rw [Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right, iteratedDeriv_fun_id_zero, ite_true, mul_one,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    · intro i _ hi
      simp only [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
    · intro hNot
      have hIndex : 1 ∈ Finset.range (n + 1 + 1) := Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos _))
      exact (hNot hIndex).elim
  rw [hEq.iteratedDeriv_eq, iteratedDeriv_const_add (Nat.succ_pos _) c, hMul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hDegree : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hDegree]

/-- Near the origin, a germ with a jointly analytic
vertical quotient has the shifted slice Taylor coefficients at every nearby base point. -/
private lemma eventuallyTaylorCoeffOfVerticalDivision {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E × ℝ → ℝ}
    (hG : AnalyticAt ℝ G 0)
    (hEq : ∀ᶠ point in 𝓝 (0 : E × ℝ), F point = F (point.1, 0) + point.2 * G point) :
    ∀ᶠ a in 𝓝 (0 : E), ∀ n : ℕ,
      iteratedDeriv (n + 1) (fun t ↦ F (a, t)) 0 / ((n + 1).factorial : ℝ) =
        iteratedDeriv n (fun t ↦ G (a, t)) 0 / (n.factorial : ℝ) := by
  -- One open neighborhood suffices for all orders before restricting to each slice.
  obtain ⟨V, hVeq, hV, hV0⟩ := mem_nhds_iff.mp hEq
  have hNear : ∀ᶠ a : E in 𝓝 0, (a, (0 : ℝ)) ∈ V ∧ AnalyticAt ℝ G (a, 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
      (Filter.inter_mem (hV.mem_nhds hV0) hG.eventually_analyticAt)
  filter_upwards [hNear] with a ha n
  have hSlice : AnalyticAt ℝ (fun t : ℝ ↦ G (a, t)) 0 :=
    ha.2.comp (analyticAt_const.prod analyticAt_id)
  have hMem : ∀ᶠ t : ℝ in 𝓝 0, (a, t) ∈ V :=
    (continuous_const.prodMk continuous_id).continuousAt (hV.mem_nhds ha.1)
  have hSliceEq : (fun t : ℝ ↦ F (a, t)) =ᶠ[𝓝 0] fun t ↦ F (a, 0) + t * G (a, t) :=
    hMem.mono fun t ht ↦ hVeq ht
  exact taylorCoeffOfVerticalDivision hSlice hSliceEq n

/-- A finite vertical Taylor expansion has a jointly
analytic remainder after factoring out the first omitted power. -/
private lemma existsVerticalTaylorExpansion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × ℝ → ℝ} (hF : AnalyticAt ℝ F 0) (degree : ℕ) :
    ∃ tail : E × ℝ → ℝ, AnalyticAt ℝ tail 0 ∧
      tail 0 = iteratedDeriv degree (fun t ↦ F (0, t)) 0 / (degree.factorial : ℝ) ∧
      ∀ᶠ z in 𝓝 (0 : E × ℝ), F z = (∑ i ∈ Finset.range degree,
        iteratedDeriv i (fun t ↦ F (z.1, t)) 0 / (i.factorial : ℝ) * z.2 ^ i) + z.2 ^ degree * tail z := by
  induction degree generalizing F with
  | zero =>
    -- The empty Taylor polynomial leaves the original analytic germ.
    refine ⟨F, hF, ?_, Filter.Eventually.of_forall fun z ↦ ?_⟩
    · simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, Prod.mk_zero_zero]
    · simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
  | succ degree ih =>
    obtain ⟨G, hG, hEq⟩ := existsAnalyticVerticalDividedDifference hF
    obtain ⟨tail, hTail, hTailOrigin, hTaylor⟩ := ih hG
    have hCoeffs := eventuallyTaylorCoeffOfVerticalDivision hG hEq
    have hAtOrigin := hCoeffs.self_of_nhds
    refine ⟨tail, hTail, hTailOrigin.trans (hAtOrigin degree).symm, ?_⟩
    -- Put the constant term back and multiply the smaller Taylor expansion by the parameter.
    filter_upwards [hEq, hTaylor, continuous_fst.continuousAt.eventually hCoeffs] with z hz hExpanded hRec
    have hTerms : (∑ i ∈ Finset.range degree,
        iteratedDeriv (i + 1) (fun t ↦ F (z.1, t)) 0 / ((i + 1).factorial : ℝ) * z.2 ^ (i + 1)) =
        z.2 * ∑ i ∈ Finset.range degree,
          iteratedDeriv i (fun t ↦ G (z.1, t)) 0 / (i.factorial : ℝ) * z.2 ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hRec i, pow_succ']
      exact mul_left_comm _ _ _
    calc
      F z = F (z.1, 0) + z.2 * G z := hz
      _ = _ := by
        rw [hExpanded, Finset.sum_range_succ', hTerms, iteratedDeriv_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, mul_add, pow_succ']
        ring

/-- A germ of vertical order `degree + 1` admits a
centered vertical expansion without the degree-`degree` term. Its lower
coefficients vanish at the base origin and its leading factor is a unit there. -/
lemma ReasLib.exists_centered_vertical_expansion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : E × ℝ → ℝ}
    (hF : AnalyticAt ℝ F 0) {degree : ℕ}
    (hOrder : analyticOrderAt (fun t : ℝ ↦ F (0, t)) 0 = ((degree + 1 : ℕ) : ℕ∞)) :
    ∃ (shift : E → ℝ) (lower : ℕ → E → ℝ) (leading : E × ℝ → ℝ),
      AnalyticAt ℝ shift 0 ∧ shift 0 = 0 ∧ AnalyticAt ℝ leading 0 ∧ leading 0 ≠ 0 ∧
      (∀ i < degree, AnalyticAt ℝ (lower i) 0 ∧ lower i 0 = 0) ∧
      ∀ᶠ q in 𝓝 (0 : E × ℝ), F (q.1, shift q.1 + q.2) =
        q.2 ^ (degree + 1) * leading q + ∑ i ∈ Finset.range degree, q.2 ^ i * lower i q.1 := by
  -- Translate first so the penultimate coefficient vanishes as a base germ.
  obtain ⟨shift, hShift, hShiftZero, hTranslated, hPenultimate, hLower, hLeading⟩ :=
    existsCenteredVerticalTranslation hF hOrder
  let translated (q : E × ℝ) := F (q.1, shift q.1 + q.2)
  let lower (i : ℕ) (a : E) := iteratedDeriv i (fun t ↦ translated (a, t)) 0 / (i.factorial : ℝ)
  obtain ⟨leading, hLeadingAnalytic, hLeadingVal, hExpand⟩ :=
    existsVerticalTaylorExpansion hTranslated (degree + 1)
  have hCentralSlice : (fun t : ℝ ↦ translated (0, t)) = fun t ↦ F (0, t) := by
    simp only [translated, hShiftZero, zero_add]
  have hLeadingNe : leading 0 ≠ 0 := by
    rw [hLeadingVal, hCentralSlice]
    exact div_ne_zero hLeading (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine ⟨shift, lower, leading, hShift, hShiftZero, hLeadingAnalytic, hLeadingNe, ?_, ?_⟩
  · intro i hi
    -- The coefficients are analytic vertical derivatives restricted to the zero section.
    have hBase (a : E) : AnalyticAt ℝ (fun v : E ↦ (v, (0 : ℝ))) a :=
      analyticAt_id.prod analyticAt_const
    have hCoeff : AnalyticAt ℝ (fun a : E ↦ iteratedDeriv i (fun t ↦ translated (a, t)) 0) 0 :=
      (analyticAtVerticalDeriv hTranslated i).comp_of_eq (hBase 0) Prod.mk_zero_zero
    refine ⟨hCoeff.div_const, ?_⟩
    dsimp only [lower]
    rw [hCentralSlice, hLower i (hi.trans (Nat.lt_succ_self _)), zero_div]
  · filter_upwards [hExpand, continuous_fst.continuousAt.eventually hPenultimate] with q hq hPen
    have hZero : lower degree q.1 = 0 := by
      dsimp only [lower, translated]
      rw [hPen, zero_div]
    have hPolynomial : (∑ i ∈ Finset.range (degree + 1), lower i q.1 * q.2 ^ i) =
        ∑ i ∈ Finset.range degree, q.2 ^ i * lower i q.1 := by
      rw [Finset.sum_range_succ, hZero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact hq.trans ((congrArg (· + q.2 ^ (degree + 1) * leading q) hPolynomial).trans (add_comm _ _))
