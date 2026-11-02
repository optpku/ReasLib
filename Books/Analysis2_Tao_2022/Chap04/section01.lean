module

public import ReasLib.Analysis.Analytic.RealPowerSeries
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

section Chap04
section Section01

/- Definition 4.1.1: For `a ∈ ℝ`, a formal power series centered at `a` is given by a sequence of real coefficients `(c_n)_{n≥0}`, corresponding to the formal expression `∑_{n=0}^∞ c_n (x - a)^n` in the indeterminate `x`; its `n`th coefficient is `coeff n`. -/
#check (FormalPowerSeriesCenteredAt : ℝ → Type)

/- Definition 4.1.2 (Radius of convergence): for a formal power series `∑_{n=0}^∞ c_n (x-a)^n`, let `L = limsup_{n→∞} |c_n|^(1/n)` (valued in `[0, +∞]`); the radius of convergence is `R = 1 / L`, with the conventions `1/0 = +∞` and `1/(+∞) = 0`. -/
#check (FormalPowerSeriesCenteredAt.radiusOfConvergence : ∀ {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a),
    ENNReal)

/-- Definition 4.1.3: Define the function `f : ℝ \ {1} → ℝ` by `f(x) = 1 / (1 - x)`. -/
noncomputable def reciprocalOneSub (x : {x : ℝ // x ≠ 1}) : ℝ :=
  1 / (1 - (x : ℝ))

/-- Points of `(-1, 1)` are distinct from `1`. -/
lemma ne_one_of_mem_Ioo_neg_one_one {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : x ≠ 1 :=
  ne_of_lt hx.2

/-- The total real extension of `x ↦ 1 / (1 - x)`. -/
noncomputable def reciprocalOneSub_ext : ℝ → ℝ :=
  fun y => 1 / (1 - y)

/-- The total extension agrees with `reciprocalOneSub` away from `1`. -/
lemma reciprocalOneSub_ext_eq (x : ℝ) (hx : x ≠ 1) :
    reciprocalOneSub_ext x = reciprocalOneSub ⟨x, hx⟩ :=
  rfl

/-- Lemma 4.1.1: For every `x ∈ (-1, 1)`, one has `∑' n, x^n = 1/(1-x) = f(x)` (with `f = reciprocalOneSub`), and in particular `f` is real analytic at `0`. -/
lemma geometric_series_eq_reciprocalOneSub_and_analyticAt_zero :
    (∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (-1 : ℝ) 1,
      (∑' n : ℕ, x ^ n) = 1 / (1 - x)
      ∧ 1 / (1 - x) = reciprocalOneSub_ext x)
    ∧ AnalyticAt ℝ reciprocalOneSub_ext 0 :=
  by
    constructor
    · intro x hx
      have hAbs : |x| < 1 := abs_lt.mpr ⟨hx.1, hx.2⟩
      constructor
      · simpa [one_div] using (tsum_geometric_of_abs_lt_one hAbs)
      · simp [reciprocalOneSub_ext]
    · change AnalyticAt ℝ (fun y : ℝ => 1 / (1 - y)) 0
      simpa [one_div] using
        (analyticAt_inv_one_sub (𝕜 := ℝ) (𝕝 := ℝ))

/-- Points of `(1, 3)` are distinct from `1`. -/
lemma ne_one_of_mem_Ioo_one_three {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) : x ≠ 1 :=
  by
    linarith [hx.1]

/-- Helper for Lemma 4.1.2: for `x ∈ (1,3)`, the shifted variable satisfies `|x-2| < 1`. -/
private lemma abs_sub_two_lt_one {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    |x - 2| < 1 := by
  have hxLower : -1 < x - 2 := by linarith [hx.1]
  have hxUpper : x - 2 < 1 := by linarith [hx.2]
  exact abs_lt.mpr ⟨hxLower, hxUpper⟩

/-- Helper for Lemma 4.1.2: rewrite each shifted alternating term as a negated geometric term. -/
private lemma alternating_term_eq_neg_geometric (x : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n = -((((-1 : ℝ) * (x - 2)) ^ n)) := by
  calc
    (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n
        = ((-1 : ℝ) ^ n * (-1 : ℝ)) * (x - 2) ^ n := by rw [pow_succ]
    _ = (-1 : ℝ) * (((-1 : ℝ) ^ n) * (x - 2) ^ n) := by ring
    _ = (-1 : ℝ) * ((((-1 : ℝ) * (x - 2)) ^ n)) := by rw [← mul_pow]
    _ = -((((-1 : ℝ) * (x - 2)) ^ n)) := by ring

/-- Helper for Lemma 4.1.2: the shifted alternating geometric series sums to `1/(1-x)` on `(1,3)`. -/
private lemma shifted_geometric_tsum {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n) = 1 / (1 - x) := by
  have hAbs' : |x - 2| < 1 := abs_sub_two_lt_one hx
  have hAbs : |(-1 : ℝ) * (x - 2)| < 1 := by
    simpa [abs_sub_comm] using hAbs'
  calc
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n)
        = ∑' n : ℕ, -((((-1 : ℝ) * (x - 2)) ^ n)) := by
            congr with n
            exact alternating_term_eq_neg_geometric x n
    _ = -(∑' n : ℕ, (((-1 : ℝ) * (x - 2)) ^ n)) := by
          simpa using (tsum_neg (f := fun n : ℕ => (((-1 : ℝ) * (x - 2)) ^ n)))
    _ = -((1 : ℝ) / (1 - ((-1 : ℝ) * (x - 2)))) := by
          simpa [one_div] using congrArg (fun t : ℝ => -t) (tsum_geometric_of_abs_lt_one hAbs)
    _ = 1 / (1 - x) := by
          have hshift : x - 1 = -(1 - x) := by ring
          calc
            -((1 : ℝ) / (1 - ((-1 : ℝ) * (x - 2)))) = -(x - 1)⁻¹ := by ring_nf
            _ = -((-(1 - x))⁻¹) := by rw [hshift]
            _ = -(-((1 - x)⁻¹)) := by rw [inv_neg]
            _ = (1 - x)⁻¹ := by ring
            _ = 1 / (1 - x) := by rw [one_div]

/-- Lemma 4.1.2: For every `x ∈ (1, 3)`, one has `∑' n, (-1)^(n+1) (x-2)^n = 1/(1-x) = f(x)` (with `f = reciprocalOneSub`); in particular, `f` is real analytic at `2`. -/
lemma shifted_geometric_series_eq_reciprocalOneSub_and_analyticAt_two :
    (∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (1 : ℝ) 3,
      (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n) = 1 / (1 - x)
      ∧ 1 / (1 - x) = reciprocalOneSub ⟨x, ne_one_of_mem_Ioo_one_three hx⟩)
    ∧ AnalyticAt ℝ reciprocalOneSub_ext 2 :=
  by
    constructor
    · intro x hx
      constructor
      · exact shifted_geometric_tsum hx
      · simp [reciprocalOneSub]
    · change AnalyticAt ℝ (fun y : ℝ => 1 / (1 - y)) 2
      have hsub : AnalyticAt ℝ (fun y : ℝ => 1 - y) 2 :=
        analyticAt_const.sub analyticAt_id
      have hne : (1 - (2 : ℝ)) ≠ 0 := by norm_num
      simpa [one_div] using! hsub.inv hne

/-- Helper for Lemma 4.1.2: for `x ∈ (1,3)`, the shifted variable satisfies `|x-2| < 1`. -/
lemma helperForLemma_4_1_2_abs_shift_lt_one {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    |x - 2| < 1 := by
  exact abs_sub_two_lt_one hx

/-- Helper for Lemma 4.1.2: rewrite each shifted alternating term as a negated geometric term. -/
lemma helperForLemma_4_1_2_alternating_term_as_neg_geometric (x : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n = -((((-1 : ℝ) * (x - 2)) ^ n)) := by
  exact alternating_term_eq_neg_geometric x n

/-- Helper for Lemma 4.1.2: the shifted alternating geometric series sums to `1/(1-x)` on `(1,3)`. -/
lemma helperForLemma_4_1_2_tsum_identity {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 3) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (x - 2) ^ n) = 1 / (1 - x) := by
  exact shifted_geometric_tsum hx

/-- Helper for Lemma 4.1.2: the extension `reciprocalOneSub_ext` is real-analytic at `2`. -/
lemma helperForLemma_4_1_2_analyticAt_two : AnalyticAt ℝ reciprocalOneSub_ext 2 := by
  exact shifted_geometric_series_eq_reciprocalOneSub_and_analyticAt_two.2

/-- Helper for Theorem 4.1.3: translate a scalar formal multilinear series to a ball expansion centered at `a` by composition with subtraction. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_shiftedHasFPowerSeriesOnBall
    {a : ℝ} (p : FormalMultilinearSeries ℝ ℝ ℝ) (hpos : 0 < p.radius) :
    HasFPowerSeriesOnBall (fun x : ℝ => p.sum (x - a)) p a p.radius := by
  simpa [zero_add] using (p.hasFPowerSeriesOnBall hpos).comp_sub a

/-- Helper for Theorem 4.1.3: pick an intermediate `NNReal` radius strictly between `r` and the convergence radius. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_existsStrictIntermediateRadius
    {a r : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hrR : ENNReal.ofReal r < f.radiusOfConvergence) :
    ∃ ρ : NNReal, ENNReal.ofReal r < (ρ : ENNReal) ∧ (ρ : ENNReal) < f.radiusOfConvergence := by
  exact ENNReal.lt_iff_exists_nnreal_btwn.mp hrR

/-- Helper for Theorem 4.1.3: if `r < ρ`, then `[a-r, a+r]` lies in the open ball `Metric.ball a ρ`. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_Icc_subset_ball
    {a r ρ : ℝ} (hrρ : r < ρ) :
    Set.Icc (a - r) (a + r) ⊆ Metric.ball a ρ := by
  simpa only [Real.closedBall_eq_Icc] using (Metric.closedBall_subset_ball (x := a) hrρ)

/-- Helper for Theorem 4.1.3: rewrite both partial sums and total sums in textbook coefficient form. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_rewriteSeriesForms
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    ((fun N x => (FormalMultilinearSeries.ofScalars ℝ f.coeff).partialSum N (x - a)) =
      (fun N x => (Finset.range N).sum (fun n => f.coeff n * (x - a) ^ n)))
    ∧
    ((fun x => (FormalMultilinearSeries.ofScalars ℝ f.coeff).sum (x - a)) =
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)) := by
  constructor
  · funext N x
    exact f.partialSum_eq N x
  · funext x
    exact f.sum_eq x

/-- Helper for Theorem 4.1.3: inside the convergence radius, the scalar-series sum function is continuous. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_3_continuousAt_inside_radius
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hx : ENNReal.ofReal |x - a| < f.radiusOfConvergence) :
    ContinuousAt (fun y => ∑' n, f.coeff n * (y - a) ^ n) x := by
  exact f.continuousAt hx

/-- Helper for Theorem 4.1.1: identify the textbook radius with the formal multilinear-series radius. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_radius_eq_ofScalarsRadius {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a) :
    f.radiusOfConvergence = (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius :=
  FormalPowerSeriesCenteredAt.radiusOfConvergence_eq_ofScalarsRadius f

/-- Helper for Theorem 4.1.1: summability of scalar terms forces weighted norms to tend to `0`. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_tendsto_weightedNorm_zero_of_summable
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hs : Summable (fun n : ℕ => f.coeff n * (x - a) ^ n)) :
    Filter.Tendsto (fun n : ℕ => ‖f.coeff n‖ * ‖x - a‖ ^ n) Filter.atTop (nhds 0) := by
  have hzero : Filter.Tendsto (fun n : ℕ => f.coeff n * (x - a) ^ n) Filter.atTop (nhds (0 : ℝ)) :=
    hs.tendsto_atTop_zero
  have hnorm : Filter.Tendsto (fun n : ℕ => ‖f.coeff n * (x - a) ^ n‖) Filter.atTop
      (nhds ‖(0 : ℝ)‖) :=
    hzero.norm
  simpa [norm_mul, norm_pow] using hnorm

/-- Helper for Theorem 4.1.1: if the scalar series at `x` is summable, then `|x-a|` lies within the radius. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_1_ofRealAbs_le_radius_of_summable
    {a x : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hs : Summable (fun n : ℕ => f.coeff n * (x - a) ^ n)) :
    ENNReal.ofReal |x - a| ≤ f.radiusOfConvergence := by
  exact f.ofReal_abs_sub_le_radius_of_summable hs

/-- Helper for Theorem 4.1.4: identify the convergence-radius set with the corresponding emetric ball. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_ball_eq_insideRadiusSet
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    Metric.eball a (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius =
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
  exact f.eball_eq

/-- Helper for Theorem 4.1.4: derivative power-series expansion on the convergence ball. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_derivHasFPowerSeriesOnBall
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    HasFPowerSeriesOnBall
      (fun x => deriv (fun y => (FormalMultilinearSeries.ofScalars ℝ f.coeff).sum (y - a)) x)
      ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        ((FormalMultilinearSeries.ofScalars ℝ f.coeff).derivSeries)))
      a
      (FormalMultilinearSeries.ofScalars ℝ f.coeff).radius := by
  exact f.hasFPowerSeriesOnBall_deriv hRpos

/-- Helper for Theorem 4.1.4: rewrite derivative-series partial sums in textbook coefficient form. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_rewriteDerivedPartialSums
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) :
    (fun N x =>
      ((((ContinuousLinearMap.apply ℝ ℝ) (1 : ℝ)).compFormalMultilinearSeries
        ((FormalMultilinearSeries.ofScalars ℝ f.coeff).derivSeries)).partialSum N (x - a)))
      =
    (fun N x =>
      (Finset.range N).sum (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n)) ) := by
  exact f.derivSeries_partialSum_eq

/-- Helper for Theorem 4.1.4: differentiability of the power-series sum on its open convergence interval. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_4_differentiableOn_insideRadius
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence) :
    DifferentiableOn ℝ
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence} := by
  exact f.differentiableOn hRpos

/-- Helper for Theorem 4.1.5: endpoints of `Set.uIcc y z` satisfy the same radius bound inherited from the interval hypothesis. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_endpoint_radius_bounds
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    ENNReal.ofReal |y - a| < f.radiusOfConvergence
      ∧ ENNReal.ofReal |z - a| < f.radiusOfConvergence := by
  exact ⟨hsub Set.left_mem_uIcc, hsub Set.right_mem_uIcc⟩

/-- Helper for Theorem 4.1.5: every point of `Set.uIcc y z` has distance to `a` bounded by the maximum endpoint distance. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_abs_sub_le_maxEndpoint
    {a y z x : ℝ} (hx : x ∈ Set.uIcc y z) :
    |x - a| ≤ max |y - a| |z - a| := by
  exact Real.abs_sub_le_max_abs_sub_of_mem_uIcc hx

/-- Helper for Theorem 4.1.5: each monomial term `x ↦ c_n (x-a)^n` is continuous. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_term_continuous
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) :
    Continuous (fun x : ℝ => f.coeff n * (x - a) ^ n) := by
  exact continuous_const.mul ((continuous_id.sub continuous_const).pow n)

/-- Helper for Theorem 4.1.5: package the `n`th term as a continuous map on `ℝ`. -/
noncomputable def FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_termContinuousMap
    {a : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) : C(ℝ, ℝ) :=
  f.termContinuousMap n

/-- Helper for Theorem 4.1.5: the supremum norms of restricted terms on `Set.uIcc y z` form a summable series. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_summable_restrictedTermNorms
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}) :
    Summable (fun n : ℕ =>
      ‖(FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_termContinuousMap (a := a) f n).restrict
        (⟨Set.uIcc y z, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
  exact f.summable_norm_restrict_termContinuousMap hsub

/-- Helper for Theorem 4.1.5: the interval integral of each term has the textbook antiderivative form. -/
lemma FormalPowerSeriesCenteredAt.helperForTheorem_4_1_5_intervalIntegral_term_formula
    {a y z : ℝ} (f : FormalPowerSeriesCenteredAt a) (n : ℕ) :
    (∫ x in y..z, f.coeff n * (x - a) ^ n)
      = f.coeff n * (((z - a) ^ (n + 1) - (y - a) ^ (n + 1)) / (n + 1 : ℝ)) := by
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ n) a]
  simp [integral_pow, sub_eq_add_neg]

/- Theorem 4.1.1: (Divergence outside the radius of convergence) for a power series with center `a` and coefficients `c_n`, if `|x - a| > R` where `R` is the radius of convergence, then `∑ n, c_n * (x - a)^n` diverges at `x`. -/
#check (FormalPowerSeriesCenteredAt.diverges_outside_radius : ∀ {a x : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hx : f.radiusOfConvergence < ENNReal.ofReal |x - a|),
    ¬Summable (fun n : ℕ => f.coeff n * (x - a) ^ n))

/- Theorem 4.1.2: If `|x - a| < R` for a power series `∑ n, c_n (x-a)^n` with radius of convergence `R`, then `∑ n, c_n (x-a)^n` converges absolutely at `x`. -/
#check (FormalPowerSeriesCenteredAt.converges_absolutely_inside_radius : ∀ {a x : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hx : ENNReal.ofReal |x - a| < f.radiusOfConvergence),
    Summable (fun n : ℕ => |f.coeff n * (x - a) ^ n|))

/- Theorem 4.1.3: (Uniform convergence on compact subintervals) for a power series centered at `a`, if `0 < r < R` (with `R` the radius of convergence), then the partial sums converge uniformly on `[a-r, a+r]` to the series sum; in particular, the sum function is continuous at every point where `|x-a| < R`. -/
#check (FormalPowerSeriesCenteredAt.uniformly_converges_on_compact_subintervals : ∀ {a r : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < f.radiusOfConvergence),
    TendstoUniformlyOn
        (fun N x => (Finset.range N).sum (fun n => f.coeff n * (x - a) ^ n))
        (fun x => ∑' n, f.coeff n * (x - a) ^ n)
        Filter.atTop
        (Set.Icc (a - r) (a + r))
      ∧
      ∀ x : ℝ,
        ENNReal.ofReal |x - a| < f.radiusOfConvergence →
          ContinuousAt (fun y => ∑' n, f.coeff n * (y - a) ^ n) x)

/- Theorem 4.1.4: (Term-by-term differentiation of a power series): if a power series centered at `a` has positive radius of convergence `R`, then its sum function is differentiable at every point `x` with `|x - a| < R`; moreover, for every `r` with `0 < r < R`, the derived series converges uniformly to the derivative on `[a - r, a + r]`. -/
#check (FormalPowerSeriesCenteredAt.term_by_term_differentiation_of_power_series : ∀ {a : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence),
    DifferentiableOn ℝ
      (fun x => ∑' n, f.coeff n * (x - a) ^ n)
      {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}
    ∧
      ∀ r : ℝ,
        0 < r →
          ENNReal.ofReal r < f.radiusOfConvergence →
            TendstoUniformlyOn
              (fun N x => (Finset.range N).sum (fun n => ((n + 1 : ℝ) * f.coeff (n + 1) * (x - a) ^ n))
              )
              (fun x => deriv (fun y => ∑' n, f.coeff n * (y - a) ^ n) x)
              Filter.atTop
              (Set.Icc (a - r) (a + r)))

/- Theorem 4.1.5: (Term-by-term integration of a power series) let `f(x) = ∑' n, c_n (x-a)^n` be a power series with positive radius of convergence; for any closed interval `[y, z]` contained in the convergence region, `∫ x in y..z, f x` equals the term-by-term antiderivative series evaluated at `z` and `y`. -/
#check (FormalPowerSeriesCenteredAt.term_by_term_integration_of_power_series : ∀ {a y z : ℝ}
    (f : FormalPowerSeriesCenteredAt a)
    (hRpos : 0 < f.radiusOfConvergence)
    (hsub : Set.uIcc y z ⊆ {x : ℝ | ENNReal.ofReal |x - a| < f.radiusOfConvergence}),
    (∫ x in y..z, (∑' n : ℕ, f.coeff n * (x - a) ^ n)) =
      ∑' n : ℕ,
        f.coeff n * (((z - a) ^ (n + 1) - (y - a) ^ (n + 1)) / (n + 1 : ℝ)))

end Section01
end Chap04
