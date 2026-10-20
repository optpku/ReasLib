module

public import ReasLib.Analysis.SpecificLimits.FunctionSequences
public import ReasLib.MeasureTheory.Integral.PointwiseConvergence

@[expose] public section

open scoped Topology

section Chap03
section Section02

/-- Definition 3.2: Pointwise convergence. A sequence of functions
`f` converges pointwise to `g` on `X` if for every `x`, the sequence
`n ↦ f n x` tends to `g x` (equivalently: for every `x` and `ε > 0` there
exists `N` such that for all `n ≥ N`, `dist (f n x) (g x) < ε`). -/
def PointwiseConvergent {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  ∀ x : X, Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (𝓝 (g x))

/- Example 3.2.3: for any fixed `x ∈ ℝ`, the sequence `n ↦ x / n`
converges to `0` as `n → ∞`. -/
#check (tendsto_const_div_atTop_nhds_zero_nat : ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => x / (n : ℝ)) Filter.atTop (𝓝 (0 : ℝ)))

/-- Helper for Example 3.2.4: if `0 ≤ r < 1` then `|r| < 1`. -/
lemma helperForExample_3_2_4_abs_lt_one_of_nonneg_of_lt_one
    {r : ℝ} (hr : 0 ≤ r) (h : r < 1) : |r| < 1 := by
  simp [abs_of_nonneg hr, h]

/- Helper for Example 3.2.4: if `r ≤ 1` and `¬ r < 1`, then `r = 1`. -/
#check (eq_of_le_of_not_lt : ∀ {r : ℝ}, r ≤ 1 → ¬ r < 1 → r = 1)

/- Example 3.2.4: for `f^{(n)}(x) := x^n` on `[0,1]`, the pointwise limit
`f` is given by `f(x) = 0` for `0 ≤ x < 1` and `f(1) = 1`. -/
#check (Real.tendsto_pow_on_Icc_zero_one : PointwiseConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) ^ n)
      (fun x => if (x : ℝ) < 1 then 0 else 1))

/- Helper for Example 3.2.5: the within-neighborhood filter on `Ico 0 1` at `1` is nontrivial. -/
#check (right_nhdsWithin_Ico_neBot (by norm_num : (0 : ℝ) < 1) : Filter.NeBot (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ)))

/- Example 3.2.5: for `f^{(n)}(x) = x^n` on `[0,1)`, each `f^{(n)}` has
limit `1` as `x → 1` within `[0,1)`, while the pointwise limit on `[0,1)`
is `0`, so iterated limits need not agree and pointwise convergence does
not preserve limits. -/
#check (Real.pow_iterated_limits_on_Ico_zero_one : (∀ n : ℕ,
      Filter.Tendsto (fun x : ℝ => x ^ n) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (1 : ℝ))) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (𝓝 (0 : ℝ))) ∧
    (Filter.Tendsto (fun x : ℝ => (0 : ℝ)) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (0 : ℝ))) ∧
    (¬ Filter.Tendsto (fun x : ℝ => (0 : ℝ)) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (1 : ℝ))))

/- A spike function on `[0,1]` used in a pointwise-convergence counterexample. -/
#check (MeasureTheory.spikeFunction : ℕ → ℝ → ℝ)

/- Helper for Example 3.2.6: rewrite `spikeFunction` as an indicator of an interval. -/
#check (MeasureTheory.spikeFunction_eq_indicator : ∀ (n : ℕ),
    MeasureTheory.spikeFunction n =
      Set.indicator (Set.Icc (1 / (2 * (n + 1 : ℝ))) (1 / (n + 1 : ℝ)))
        (fun _ : ℝ => 2 * (n + 1 : ℝ)))

/- Helper for Example 3.2.6: basic inequalities for the spike interval endpoints. -/
#check (MeasureTheory.spikeFunction_endpoints : ∀ (n : ℕ),
    (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) ∧
    1 / (2 * (n + 1 : ℝ)) ≤ 1 / (n + 1 : ℝ) ∧
    1 / (n + 1 : ℝ) ≤ (1 : ℝ))

/- Helper for Example 3.2.6: the spike functions are eventually zero at each point. -/
#check (MeasureTheory.eventually_spikeFunction_eq_zero : ∀ (x : ℝ),
    (∀ᶠ n in Filter.atTop, MeasureTheory.spikeFunction n x = 0))

/- Helper for Example 3.2.6: the spike functions are interval integrable on `[0,1]`. -/
#check (MeasureTheory.intervalIntegrable_spikeFunction : ∀ (n : ℕ),
    IntervalIntegrable (MeasureTheory.spikeFunction n) (μ := MeasureTheory.volume) (0 : ℝ) 1)

/- Helper for Example 3.2.6: the spike interval integral equals `1`. -/
#check (MeasureTheory.intervalIntegral_spikeFunction : ∀ (n : ℕ),
    ∫ x in (0 : ℝ)..(1 : ℝ), MeasureTheory.spikeFunction n x = (1 : ℝ))

/- Example 3.2.6: the spike functions on `[0,1]` converge pointwise to `0`, each has
integral `1`, and hence the limit of the integrals is not the integral of the pointwise
limit. -/
#check (MeasureTheory.spikeFunction_pointwise_integral_counterexample : PointwiseConvergent MeasureTheory.spikeFunction (fun _ : ℝ => 0) ∧
    (∀ n : ℕ,
      IntervalIntegrable (MeasureTheory.spikeFunction n) (μ := MeasureTheory.volume) (0 : ℝ) 1) ∧
    (∀ n : ℕ, ∫ x in (0 : ℝ)..(1 : ℝ), MeasureTheory.spikeFunction n x = (1 : ℝ)) ∧
    (∫ x in (0 : ℝ)..(1 : ℝ), (0 : ℝ)) = (0 : ℝ) ∧
    (Filter.Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(1 : ℝ), MeasureTheory.spikeFunction n x)
        Filter.atTop (𝓝 (1 : ℝ))) ∧
    (1 : ℝ) ≠ (0 : ℝ))

/- A moving bump function on `ℝ` given by the indicator of `[n, n+1]`. -/
#check (MeasureTheory.movingBump : ℕ → ℝ → ℝ)

/- Helper for Example 3.2.7: `movingBump` is the indicator of `[n, n+1]`. -/
#check (MeasureTheory.movingBump_eq_indicator : ∀ (n : ℕ),
    MeasureTheory.movingBump n = (Set.Icc (n : ℝ) (n + 1)).indicator (1 : ℝ → ℝ))

/- Helper for Example 3.2.7: for fixed `x`, the moving bump is eventually zero. -/
#check (MeasureTheory.eventually_movingBump_eq_zero : ∀ (x : ℝ),
    (fun n : ℕ => MeasureTheory.movingBump n x) =ᶠ[Filter.atTop] (fun _ : ℕ => (0 : ℝ)))

/-- Helper for Example 3.2.7: the Lebesgue measure of `[n, n+1]` is `1`. -/
lemma helperForExample_3_2_7_volume_real_Icc_nat (n : ℕ) :
    MeasureTheory.volume.real (Set.Icc (n : ℝ) (n + 1)) = (1 : ℝ) := by
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Nat.le_succ n)
  simpa [Real.volume_real_Icc_of_le hle]

/- Helper for Example 3.2.7: the integral of `movingBump n` is `1`. -/
#check (MeasureTheory.integral_movingBump : ∀ (n : ℕ),
    (∫ x : ℝ, MeasureTheory.movingBump n x) = (1 : ℝ))

/- Example 3.2.7: [Moving bump: pointwise convergence does not commute with integration]
for `f_n` the indicator of `[n, n+1]`, (1) `f_n(x) → 0` pointwise on `ℝ`,
(2) `∫ f_n = 1` for all `n`, and (3) `∫ (lim_n f_n) = 0`, hence
`lim_n ∫ f_n ≠ ∫ lim_n f_n`. -/
#check (MeasureTheory.movingBump_pointwise_integral_counterexample : PointwiseConvergent MeasureTheory.movingBump (fun _ : ℝ => 0) ∧
    (∀ n : ℕ, ∫ x, MeasureTheory.movingBump n x = (1 : ℝ)) ∧
    ((∫ x : ℝ, (0 : ℝ)) = (0 : ℝ)) ∧
    (Filter.Tendsto (fun n : ℕ => ∫ x, MeasureTheory.movingBump n x) Filter.atTop (𝓝 (1 : ℝ))) ∧
    (1 : ℝ) ≠ (0 : ℝ))

/- Example 3.2.8: [Pointwise limit of `x^n` on `[0,1]`]. For `f_n(x) = x^n` on
`[0,1]`, the pointwise limit is `f(x) = 0` for `0 ≤ x < 1` and `f(1) = 1`. -/
#check (Real.tendsto_pow_on_Icc_zero_one : PointwiseConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) ^ n)
      (fun x => if (x : ℝ) < 1 then 0 else 1))

/-- Helper for Example 3.2.9: the pointwise limit evaluates to `1` at `x = 2`. -/
lemma helperForExample_3_2_9_limitValue_at_two :
    (if (2 : ℝ) < 1 then (0 : ℝ) else 1) = 1 := by
  have hnot : ¬ (2 : ℝ) < 1 := by
    norm_num
  simp [hnot]

/-- Helper for Example 3.2.9: the sequence `2^n` does not converge to `1`. -/
lemma helperForExample_3_2_9_not_tendsto_pow_two_nhds_one :
    ¬ Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)) Filter.atTop (𝓝 (1 : ℝ)) := by
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) 1

/- Example 3.2.9: [`x^n` does not converge uniformly on `[0,1]`]. Let `f_n(x) = x^n`
on `[0,1]`, and let `f` be the pointwise limit above. Then `f_n` does not
converge uniformly to `f` on `[0,1]`. -/
#check (Real.not_tendstoUniformly_pow_on_Icc_zero_one :
  ¬ TendstoUniformly
    (fun (n : ℕ) (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) => (x : ℝ) ^ n)
    (fun x => if (x : ℝ) < 1 then 0 else 1) Filter.atTop)

/-- On the whole real line, the powers do not converge uniformly to the function that is zero below one and one at and above one. -/
theorem not_tendstoUniformly_pow_on_Icc_zero_one :
    ¬ TendstoUniformly
      (fun (n : ℕ) (x : ℝ) => x ^ n)
      (fun x => if x < 1 then 0 else 1) Filter.atTop := by
  intro hU
  exact Real.not_tendstoUniformly_pow_on_Icc_zero_one
    (hU.comp (fun x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} => (x : ℝ)))

/-- Definition 3.3: Uniform convergence. A sequence `f` converges uniformly to `g` on
`X` if for every `ε > 0` there exists `N` such that for all `n ≥ N` and all `x`,
`dist (f n x) (g x) < ε`. In this case, `g` is the uniform limit of the sequence. -/
def UniformlyConvergent {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  TendstoUniformly f g Filter.atTop

/-- Example 3.2.10: if a sequence of functions converges uniformly to `f` on `X`,
then it converges pointwise to `f` on `X`. -/
theorem uniformlyConvergent_implies_pointwiseConvergent
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) :
    UniformlyConvergent f g → PointwiseConvergent f g := by
  intro hU
  dsimp [UniformlyConvergent, PointwiseConvergent] at *
  intro x
  simpa using
    (TendstoUniformly.tendsto_at
      (F := f) (f := g) (p := Filter.atTop) hU x)

/-- Helper for Example 3.2.11: points in `[0,1]` have absolute value at most `1`. -/
lemma helperForExample_3_2_11_abs_val_le_one
    (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) : |(x : ℝ)| ≤ 1 := by
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.property.1
  have hx1 : (x : ℝ) ≤ (1 : ℝ) := x.property.2
  simpa [abs_of_nonneg hx0] using hx1

/- Helper for Example 3.2.11: the distance from `0` to `x/n` is bounded by `1/n`. -/
#check (Real.dist_zero_div_nat_le_one_div_nat : ∀ (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) (n : ℕ),
    dist (0 : ℝ) ((x : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ))

/- Example 3.2.11: [Uniform convergence of `x/n` on `[0,1]`]. Let
`f_n(x) = x/n` on `[0,1]` and `f(x) = 0`. Then `f_n` converges uniformly
to `f` on `[0,1]`. -/
#check (Real.tendstoUniformly_div_nat_on_Icc_zero_one : UniformlyConvergent
      (X := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1})
      (Y := ℝ)
      (fun n x => (x : ℝ) / (n : ℝ))
      (fun _ => (0 : ℝ)))

/-- Example 3.2.12: (i) pointwise convergence on `X` restricts to pointwise
convergence on `E`; (ii) uniform convergence on `X` restricts to uniform
convergence on `E`. -/
theorem convergence_restrict_subset
    {X Y : Type*} [MetricSpace Y] (E : Set X)
    (f : ℕ → X → Y) (g : X → Y) :
    (PointwiseConvergent f g →
        PointwiseConvergent (X := {x : X // x ∈ E}) (Y := Y)
          (fun n x => f n x) (fun x => g x)) ∧
      (UniformlyConvergent f g →
        UniformlyConvergent (X := {x : X // x ∈ E}) (Y := Y)
          (fun n x => f n x) (fun x => g x)) := by
  refine And.intro ?hpoint ?hunif
  · intro hpoint
    dsimp [PointwiseConvergent] at hpoint ⊢
    intro x
    exact hpoint x
  · intro hunif
    exact hunif.comp (fun x : {x : X // x ∈ E} => (x : X))

end Section02
end Chap03
