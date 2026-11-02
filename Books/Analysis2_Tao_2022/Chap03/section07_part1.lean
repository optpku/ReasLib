module

public import ReasLib.Analysis.Calculus.UniformLimitExamples
public import ReasLib.Analysis.Normed.SupNormOn
public import ReasLib.Analysis.Calculus.IntervalExtension
public import ReasLib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

section Chap03
section Section07

/- sinScaledSeq -/
#check (sinScaledSeq : ∀ (n : ℕ) (x : ℝ),
    ℝ)

/-- The constant zero function on `ℝ`. -/
def sinScaledLimit : ℝ → ℝ := fun _ => 0

/- helperForProposition_3_19_norm_sinScaledSeq_le_inv_sqrt -/
#check (norm_sinScaledSeq_le_inv_sqrt : ∀ (n : ℕ) (x : ℝ),
    ‖sinScaledSeq n x - sinScaledLimit x‖ ≤ (Real.sqrt (n : ℝ))⁻¹)

/- helperForProposition_3_19_deriv_sinScaledSeq -/
#check (deriv_sinScaledSeq : ∀ (n : ℕ) (x : ℝ),
    deriv (sinScaledSeq n) x =
      (Real.sqrt (n : ℝ))⁻¹ * (Real.cos ((n : ℝ) * x) * (n : ℝ)))

/-- Helper for Proposition 3.19: the derivatives at `0` do not converge to the derivative of the limit. -/
lemma helperForProposition_3_19_not_tendsto_deriv_at_zero :
    ¬ Filter.Tendsto (fun n : ℕ => deriv (sinScaledSeq n) 0) Filter.atTop
        (nhds (deriv sinScaledLimit 0)) := by
  have hzero : deriv sinScaledLimit 0 = 0 := by
    change deriv (fun _ : ℝ => 0) 0 = 0
    exact deriv_const (x := (0 : ℝ)) (c := (0 : ℝ))
  rw [hzero]
  exact not_tendsto_deriv_sinScaledSeq_zero

/-- Proposition 3.19: for `f_n(x) = n^{-1/2} sin(n x)` on `[0, 2π]` and `f(x)=0`,
`(f_n)` converges uniformly to `f` on `[0, 2π]`, but `(f_n')` does not converge
pointwise to `f'` (hence not uniformly); in particular, `d/dx (lim f_n) ≠ lim (d/dx f_n)`. -/
theorem proposition_3_19 :
    TendstoUniformlyOn sinScaledSeq sinScaledLimit Filter.atTop
        (Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      ¬ (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Filter.Tendsto (fun n => deriv (sinScaledSeq n) x) Filter.atTop
          (nhds (deriv sinScaledLimit x))) ∧
      ¬ TendstoUniformlyOn (fun n x => deriv (sinScaledSeq n) x) (fun x => deriv sinScaledLimit x)
        Filter.atTop (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
  by
    refine And.intro ?h_uniform ?h_rest
    · exact tendstoUniformly_sinScaledSeq.tendstoUniformlyOn
    · refine And.intro ?h_not_pointwise ?h_not_uniform
      · intro hpoint
        have hx0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨le_rfl, ?_⟩
          have hpi : (0 : ℝ) ≤ Real.pi := by
            exact le_of_lt Real.pi_pos
          have htwo : (0 : ℝ) ≤ (2 : ℝ) := by
            norm_num
          exact mul_nonneg htwo hpi
        exact helperForProposition_3_19_not_tendsto_deriv_at_zero (hpoint 0 hx0)
      · intro huniform
        have hx0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          refine ⟨le_rfl, ?_⟩
          have hpi : (0 : ℝ) ≤ Real.pi := by
            exact le_of_lt Real.pi_pos
          have htwo : (0 : ℝ) ≤ (2 : ℝ) := by
            norm_num
          exact mul_nonneg htwo hpi
        have hpoint :
            Filter.Tendsto (fun n => deriv (sinScaledSeq n) 0) Filter.atTop
              (nhds (deriv sinScaledLimit 0)) :=
          TendstoUniformlyOn.tendsto_at huniform hx0
        exact helperForProposition_3_19_not_tendsto_deriv_at_zero hpoint

/- sqrtShiftedSeq -/
#check (sqrtShiftedSeq : ∀ (n : ℕ) (x : ℝ),
    ℝ)

/-- The absolute value function on `ℝ`. -/
def absFun : ℝ → ℝ := fun x => |x|

/- helperForProposition_3_20_sqrtShiftedSeq_zero_eq_absFun -/
#check (sqrtShiftedSeq_zero : sqrtShiftedSeq 0 = absFun)

/-- Helper for Proposition 3.20: `absFun` is not differentiable at `0`. -/
lemma helperForProposition_3_20_not_differentiableAt_absFun_zero :
    ¬ DifferentiableAt ℝ absFun 0 := by
  simpa [absFun] using!
    (not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0)

/-- Helper for Proposition 3.20: `Set.Icc (-1) 1` is a neighborhood of `0`. -/
lemma helperForProposition_3_20_Icc_mem_nhds_zero :
    Set.Icc (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := by
  exact Icc_mem_nhds (by norm_num) (by norm_num)

/-- Helper for Proposition 3.20: `absFun` is not differentiable on `[-1,1]`. -/
lemma helperForProposition_3_20_not_differentiableOn_absFun_Icc :
    ¬ DifferentiableOn ℝ absFun (Set.Icc (-1 : ℝ) 1) := by
  intro hdiff
  have hx0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> norm_num
  have hwithin :
      DifferentiableWithinAt ℝ absFun (Set.Icc (-1 : ℝ) 1) 0 :=
    hdiff 0 hx0
  have hAt : DifferentiableAt ℝ absFun 0 :=
    (DifferentiableWithinAt.differentiableAt hwithin
      helperForProposition_3_20_Icc_mem_nhds_zero)
  exact helperForProposition_3_20_not_differentiableAt_absFun_zero hAt

/-- Helper for Proposition 3.20: the sequence is not differentiable on `[-1,1]` at `n = 0`. -/
lemma helperForProposition_3_20_not_differentiableOn_sqrtShiftedSeq_zero :
    ¬ DifferentiableOn ℝ (sqrtShiftedSeq 0) (Set.Icc (-1 : ℝ) 1) := by
  intro hdiff
  have hx0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> norm_num
  have hwithin :
      DifferentiableWithinAt ℝ (sqrtShiftedSeq 0) (Set.Icc (-1 : ℝ) 1) 0 :=
    hdiff 0 hx0
  have hAt : DifferentiableAt ℝ (sqrtShiftedSeq 0) 0 :=
    (DifferentiableWithinAt.differentiableAt hwithin
      helperForProposition_3_20_Icc_mem_nhds_zero)
  have hAt' : DifferentiableAt ℝ absFun 0 := by
    simpa [sqrtShiftedSeq_zero, absFun] using! hAt
  exact helperForProposition_3_20_not_differentiableAt_absFun_zero hAt'

/-- Helper for Proposition 3.20: the full differentiability claim over all `n` is false. -/
lemma helperForProposition_3_20_not_forall_differentiableOn :
    ¬ (∀ n, DifferentiableOn ℝ (sqrtShiftedSeq n) (Set.Icc (-1 : ℝ) 1)) := by
  intro hdiff
  exact helperForProposition_3_20_not_differentiableOn_sqrtShiftedSeq_zero (hdiff 0)

/-- Helper for Proposition 3.20: for any `ε>0`, eventually `1/n < ε`. -/
lemma helperForProposition_3_20_eventually_inv_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ)⁻¹ < ε := by
  exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)

/-- Helper for Proposition 3.20: for any `ε>0`, eventually `(n+1)⁻¹ < ε`. -/
lemma helperForProposition_3_20_eventually_inv_succ_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ((n + 1 : ℝ)⁻¹ < ε) := by
  rcases Filter.eventually_atTop.1 (helperForProposition_3_20_eventually_inv_lt hε) with ⟨N, hN⟩
  refine Filter.eventually_atTop.2 ?_
  refine ⟨N, ?_⟩
  intro n hn
  have hN' : N ≤ n + 1 := by
    exact le_trans hn (Nat.le_succ n)
  simpa using (hN (n + 1) hN')

/- helperForProposition_3_20_norm_sqrtShiftedSeq_sub_absFun_le_inv -/
#check (norm_sqrtShiftedSeq_sub_abs_le_inv : ∀ (n : ℕ) (x : ℝ),
    ‖sqrtShiftedSeq n x - absFun x‖ ≤ (n : ℝ)⁻¹)

/- helperForProposition_3_20_differentiableAt_sqrtShiftedSeq_of_one_le -/
#check (differentiableAt_sqrtShiftedSeq : ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ),
    DifferentiableAt ℝ (sqrtShiftedSeq n) x)

/-- Helper for Proposition 3.20: differentiability on `[-1,1]` for `n ≥ 1`. -/
lemma helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_of_one_le
    (n : ℕ) (hn : 1 ≤ n) :
    DifferentiableOn ℝ (sqrtShiftedSeq n) (Set.Icc (-1 : ℝ) 1) := differentiableOn_sqrtShiftedSeq n hn

/-- Helper for Proposition 3.20: differentiability on `[-1,1]` for `n + 1`. -/
lemma helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_succ (n : ℕ) :
    DifferentiableOn ℝ (sqrtShiftedSeq (n + 1)) (Set.Icc (-1 : ℝ) 1) := by
  have hn : 1 ≤ n + 1 := by
    exact Nat.succ_le_succ (Nat.zero_le n)
  exact helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_of_one_le (n + 1) hn

/-- Proposition 3.20: define `f_n(x) = sqrt(1/n^2 + x^2)` and `f(x)=|x|`. Then
`f_n` converges uniformly to `f` on `[-1,1]`, each `f_n` (for `n ≥ 1`) is differentiable on `[-1,1]`,
and `f` is not differentiable at `0`; in particular, a uniform limit of differentiable
functions need not be differentiable. -/
theorem proposition_3_20 :
    TendstoUniformlyOn sqrtShiftedSeq absFun Filter.atTop (Set.Icc (-1 : ℝ) 1) ∧
      (∀ n, 1 ≤ n → DifferentiableOn ℝ (sqrtShiftedSeq n) (Set.Icc (-1 : ℝ) 1)) ∧
        ¬ DifferentiableAt ℝ absFun 0 :=
  by
    refine And.intro ?hUniform ?hRest
    · exact tendstoUniformly_sqrtShiftedSeq.tendstoUniformlyOn
    · refine And.intro ?hDiff ?hNotDiff
      · intro n hn
        exact helperForProposition_3_20_differentiableOn_sqrtShiftedSeq_of_one_le n hn
      · exact helperForProposition_3_20_not_differentiableAt_absFun_zero

/-- Helper for Theorem 3.9: `g` is continuous on `[a,b]` as a uniform limit of continuous
derivatives on `[a,b]`. -/
lemma helperForTheorem_3_9_continuousOn_g_Icc
    {a b : ℝ} (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    (h_unif : TendstoUniformlyOn (fun n x => deriv (f n) x) g Filter.atTop (Set.Icc a b)) :
    ContinuousOn g (Set.Icc a b) := by
  have h_cont_eventually :
      ∀ᶠ n : ℕ in Filter.atTop, ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b) :=
    Filter.eventually_atTop.2 ⟨1, fun n hn => h_diff_cont n hn⟩
  exact TendstoUniformlyOn.continuousOn h_unif h_cont_eventually.frequently

/-- Helper for Theorem 3.9: any two points of `[a,b]` are at distance at most `b - a`. -/
lemma helperForTheorem_3_9_abs_sub_le_interval_length
    {a b x x0 : ℝ} (ha : a ≤ b) (hx : x ∈ Set.Icc a b) (hx0 : x0 ∈ Set.Icc a b) :
    |x - x0| ≤ b - a := by
  simpa only [Real.dist_eq] using Real.dist_le_of_mem_Icc hx hx0

/-- Helper for Theorem 3.9: for `n ≥ 1`, `f_n x - f_n x0` is the integral of `f_n'`
between `x0` and `x`. -/
lemma helperForTheorem_3_9_sub_eq_integral_deriv
    {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n, 1 ≤ n → DifferentiableOn ℝ (f n) (Set.Icc a b))
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    {n : ℕ} (hn : 1 ≤ n) {x0 x : ℝ}
    (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    f n x - f n x0 = ∫ t in x0..x, deriv (f n) t := by
  exact (intervalIntegral.integral_deriv_eq_sub_of_differentiableOn_Icc
    (f n) (h_diff n hn) (h_diff_cont n hn) hx0 hx).symm

/- uniformLimit_of_uniformlyConvergentDerivatives -/
#check (uniformLimit_of_uniformlyConvergentDerivatives : ∀ {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (h_diff : ∀ n, 1 ≤ n → DifferentiableOn ℝ (f n) (Set.Icc a b))
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    (h_unif : TendstoUniformlyOn (fun n x => deriv (f n) x) g Filter.atTop (Set.Icc a b))
    (hx0 :
      ∃ x0 ∈ Set.Icc a b, ∃ l,
        Filter.Tendsto (fun n => f n x0) Filter.atTop (nhds l)),
    ∃ f_lim : ℝ → ℝ,
      DifferentiableOn ℝ f_lim (Set.Icc a b) ∧
        TendstoUniformlyOn f f_lim Filter.atTop (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, deriv f_lim x = g x)

/- supNormOn -/
#check (supNormOn : ∀ {α β : Type*} [NormedAddCommGroup β] (s : Set α) (f : α → β),
    ℝ)

/-- Helper for Theorem 3.10: a pointwise derivative norm on `[a,b]` is bounded by the
corresponding sup norm. -/
lemma helperForTheorem_3_10_norm_deriv_le_supNormOn
    {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖deriv (f (n + 1)) x‖ ≤
      supNormOn (Set.Icc a b) (fun y => deriv (f (n + 1)) y) := by
  exact isCompact_Icc.norm_le_supNormOn (h_diff_cont n) hx

/-- Helper for Theorem 3.10: derivative partial sums converge uniformly on `[a,b]` to the
termwise derivative series. -/
lemma helperForTheorem_3_10_tendstoUniformlyOn_derivSeries
    {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (h_summable :
      Summable
        (fun n : ℕ =>
          supNormOn (Set.Icc a b) (fun x => deriv (f (n + 1)) x))) :
    TendstoUniformlyOn
      (fun N x => (Finset.range N).sum (fun n => deriv (f (n + 1)) x))
      (fun x => tsum (fun n : ℕ => deriv (f (n + 1)) x))
      Filter.atTop (Set.Icc a b) := by
  exact tendstoUniformlyOn_tsum_nat_of_summable_supNormOn isCompact_Icc
    (fun n x => deriv (f (n + 1)) x) h_diff_cont h_summable

/-- Helper for Theorem 3.10: lifted partial sums based at `x0`, built from an integral of the
`IccExtend` of derivative partial sums. -/
noncomputable abbrev helperForTheorem_3_10_liftedPartialSum
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ) (x0 : ℝ) (N : ℕ) : ℝ → ℝ := derivPartialSumExtension ha f x0 N

/- helperForTheorem_3_10_hasDerivAt_liftedPartialSum -/
#check (hasDerivAt_derivPartialSumExtension : ∀ {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) (x : ℝ),
    HasDerivAt
      (helperForTheorem_3_10_liftedPartialSum ha f x0 N)
      (Set.IccExtend ha
        (fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) x)
      x)

/- helperForTheorem_3_10_deriv_liftedPartialSum -/
#check (deriv_derivPartialSumExtension : ∀ {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) (x : ℝ),
    deriv (helperForTheorem_3_10_liftedPartialSum ha f x0 N) x =
      Set.IccExtend ha
        (fun y : Set.Icc a b =>
          (Finset.range N).sum (fun n => deriv (f (n + 1)) y)) x)

/-- Helper for Theorem 3.10: on `[a,b]`, the derivative of the lifted partial sum equals the
raw derivative partial sum. -/
lemma helperForTheorem_3_10_deriv_liftedPartialSum_on_Icc
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    deriv (helperForTheorem_3_10_liftedPartialSum ha f x0 N) x =
      (Finset.range N).sum (fun n => deriv (f (n + 1)) x) := by
  exact deriv_derivPartialSumExtension_of_mem_Icc ha f h_diff_cont x0 N hx

/-- Helper for Theorem 3.10: each lifted partial sum is differentiable on `[a,b]`. -/
lemma helperForTheorem_3_10_differentiableOn_liftedPartialSum
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) :
    DifferentiableOn ℝ (helperForTheorem_3_10_liftedPartialSum ha f x0 N) (Set.Icc a b) := by
  exact (differentiable_derivPartialSumExtension ha f h_diff_cont x0 N).differentiableOn

/-- Helper for Theorem 3.10: the derivative of each lifted partial sum is continuous on
`[a,b]`. -/
lemma helperForTheorem_3_10_continuousOn_deriv_liftedPartialSum
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (x0 : ℝ) (N : ℕ) :
    ContinuousOn
      (fun x => deriv (helperForTheorem_3_10_liftedPartialSum ha f x0 N) x)
      (Set.Icc a b) := by
  exact (continuous_deriv_derivPartialSumExtension ha f h_diff_cont x0 N).continuousOn

/-- Helper for Theorem 3.10: on `[a,b]`, each lifted partial sum coincides with the corresponding
raw partial sum of `f`. -/
lemma helperForTheorem_3_10_lifted_eq_rawPartialSum_on_Icc
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n : ℕ, DifferentiableOn ℝ (f (n + 1)) (Set.Icc a b))
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    {x0 x : ℝ} (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (N : ℕ) :
    helperForTheorem_3_10_liftedPartialSum ha f x0 N x =
      (Finset.range N).sum (fun n => f (n + 1) x) := by
  exact derivPartialSumExtension_eq_sum_of_mem_Icc ha f h_diff h_diff_cont hx0 hx N

end Section07
end Chap03
