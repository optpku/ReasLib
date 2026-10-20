module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic


public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Analysis2_Tao_2022.Chap03.section07_part1
public import ReasLib.Analysis.Weierstrass

@[expose] public section

section Chap03
section Section07

/-- Theorem 3.10: if `f_n : [a,b] → ℝ` are differentiable with continuous derivatives,
the series `∑ ‖f_n'‖∞` (equation (3.u126)) is convergent, and `∑ f_n(x0)` converges for
some `x0 ∈ [a,b]`, then the series `∑ f_n` converges uniformly on `[a,b]` to a differentiable
function `f`, and for all `x ∈ [a,b]` one has equation (3.u127):
`f'(x) = d/dx (∑ f_n(x)) = ∑ f_n'(x)`. -/
theorem uniformLimit_of_summable_deriv_supNorm
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n : ℕ, DifferentiableOn ℝ (f (n + 1)) (Set.Icc a b))
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (h_summable :
      Summable
        (fun n : ℕ =>
          supNormOn (Set.Icc a b) (fun x => deriv (f (n + 1)) x)))
    (hx0 : ∃ x0 ∈ Set.Icc a b, Summable (fun n : ℕ => f (n + 1) x0)) :
    ∃ f_lim : ℝ → ℝ,
      DifferentiableOn ℝ f_lim (Set.Icc a b) ∧
        TendstoUniformlyOn
          (fun N x => (Finset.range N).sum (fun n => f (n + 1) x)) f_lim
          Filter.atTop (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b,
          deriv f_lim x = tsum (fun n : ℕ => deriv (f (n + 1)) x) :=
  by
    rcases hx0 with ⟨x0, hx0_mem, hx0_summable⟩
    let g : ℝ → ℝ := fun x => tsum (fun n : ℕ => deriv (f (n + 1)) x)
    have h_unif_derivSeries :
        TendstoUniformlyOn
          (fun N x => (Finset.range N).sum (fun n => deriv (f (n + 1)) x))
          g Filter.atTop (Set.Icc a b) := by
      simpa [g] using
        helperForTheorem_3_10_tendstoUniformlyOn_derivSeries f h_diff_cont h_summable
    let F : ℕ → ℝ → ℝ := fun N => helperForTheorem_3_10_liftedPartialSum ha f x0 N
    have h_diff_F : ∀ n, 1 ≤ n → DifferentiableOn ℝ (F n) (Set.Icc a b) := by
      intro n hn
      simpa [F] using
        (helperForTheorem_3_10_differentiableOn_liftedPartialSum
          (a := a) (b := b) (ha := ha) (f := f)
          h_diff_cont x0 n)
    have h_diff_cont_F :
        ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (F n) x) (Set.Icc a b) := by
      intro n hn
      simpa [F] using
        (helperForTheorem_3_10_continuousOn_deriv_liftedPartialSum
          (a := a) (b := b) (ha := ha) (f := f)
          h_diff_cont x0 n)
    have h_unif_F :
        TendstoUniformlyOn (fun n x => deriv (F n) x) g Filter.atTop (Set.Icc a b) := by
      refine Metric.tendstoUniformlyOn_iff.mpr ?_
      intro ε hε
      have hraw :
          ∀ᶠ n : ℕ in Filter.atTop,
            ∀ x ∈ Set.Icc a b,
              dist (g x) ((Finset.range n).sum (fun k => deriv (f (k + 1)) x)) < ε :=
        (Metric.tendstoUniformlyOn_iff.mp h_unif_derivSeries) ε hε
      filter_upwards [hraw] with n hn x hx
      have hderiv_eq :
          deriv (F n) x = (Finset.range n).sum (fun k => deriv (f (k + 1)) x) := by
        simpa [F] using
          (helperForTheorem_3_10_deriv_liftedPartialSum_on_Icc
            (a := a) (b := b) (ha := ha) (f := f)
            h_diff_cont x0 n hx)
      simpa [hderiv_eq] using hn x hx
    have hx0_tendsto :
        ∃ x0' ∈ Set.Icc a b, ∃ l,
          Filter.Tendsto (fun n => F n x0') Filter.atTop (nhds l) := by
      refine ⟨x0, hx0_mem, tsum (fun n : ℕ => f (n + 1) x0), ?_⟩
      simpa [F, helperForTheorem_3_10_liftedPartialSum] using
        (hx0_summable.hasSum.tendsto_sum_nat)
    rcases
      uniformLimit_of_uniformlyConvergentDerivatives
        (a := a) (b := b) ha F g h_diff_F h_diff_cont_F h_unif_F hx0_tendsto with
      ⟨f_lim, h_diff_lim, h_unif_lifted, h_deriv_lim⟩
    refine ⟨f_lim, h_diff_lim, ?_, ?_⟩
    · refine Metric.tendstoUniformlyOn_iff.mpr ?_
      intro ε hε
      have hlift :
          ∀ᶠ n : ℕ in Filter.atTop,
            ∀ x ∈ Set.Icc a b,
              dist (f_lim x) (F n x) < ε :=
        (Metric.tendstoUniformlyOn_iff.mp h_unif_lifted) ε hε
      filter_upwards [hlift] with n hn x hx
      have hEq :
          F n x = (Finset.range n).sum (fun k => f (k + 1) x) := by
        simpa [F] using
          (helperForTheorem_3_10_lifted_eq_rawPartialSum_on_Icc
            (a := a) (b := b) (ha := ha) (f := f)
            h_diff h_diff_cont hx0_mem hx n)
      simpa [hEq] using hn x hx
    · intro x hx
      simpa [g] using h_deriv_lim x hx

/- Definition 3.11: the Weierstrass function `f : ℝ → ℝ` defined by
`f(x) = ∑_{n=1}^{∞} 4^{-n} cos(32^n π x)`. -/
#check (Weierstrass.function : ℝ → ℝ)

/- Definition 3.11: the complete defining series equation. -/
#check (Weierstrass.function_eq_tsum : ∀ x : ℝ,
    Weierstrass.function x = ∑' n : ℕ,
      ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x))

/- Helper for Proposition 3.21: each Weierstrass summand is continuous. -/
#check (Weierstrass.continuous_term :
    ∀ (n : ℕ),
    Continuous
      (fun x : ℝ =>
        ((4 : ℝ) ^ (n + 1))⁻¹ *
          Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)))

/- Helper for Proposition 3.21: rewrite Weierstrass coefficients as geometric powers.
Retained privately as Weierstrass.coeff_eq. -/

/- Helper for Proposition 3.21: the geometric majorant for Weierstrass coefficients is summable.
Retained privately as Weierstrass.summable_majorant. -/

/- Helper for Proposition 3.21: each Weierstrass summand is bounded by the geometric majorant. -/
#check (Weierstrass.norm_term_le :
    ∀ (n : ℕ) (x : ℝ),
    ‖((4 : ℝ) ^ (n + 1))⁻¹ *
        Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)‖ ≤
      (1 / 4 : ℝ) ^ (n + 1))

/- Proposition 3.21: the Weierstrass function `f` of Definition 3.11 is continuous on `ℝ`. -/
#check (Weierstrass.continuous :
    Continuous Weierstrass.function)

/- Helper for Proposition 3.22: quarter-turn cosine increments at a phase `θ` rewrite in
terms of `sin θ` and `cos θ`.
Retained privately as Real.cos_quarter_turn_increments. -/

/- Helper for Proposition 3.22: for every phase `θ`, one of the shifts by `π/2` or `3π/2`
changes cosine by at least `1` in absolute value. -/
#check (Real.exists_quarter_turn_cos_sub_ge_one :
    ∀ (θ : ℝ),
    ∃ j ∈ ({1, 3} : Set ℕ),
      1 ≤ |Real.cos (θ + (j : ℝ) * Real.pi / 2) - Real.cos θ|)

/- Helper for Proposition 3.22: instantiate the phase-choice lemma at Weierstrass scale `N`.
Retained privately as Weierstrass.phase_choice. -/

/- Helper for Proposition 3.22: choose a phase index `j_N(x) ∈ {1,3}` at each scale `N`. -/
#check (Weierstrass.phaseIndex : ℝ → ℕ → ℕ)

/- Helper for Proposition 3.22: the chosen phase index lies in `{1,3}`. -/
#check (Weierstrass.phaseIndex_mem :
    ∀ (x : ℝ) (N : ℕ),
    Weierstrass.phaseIndex x N ∈ ({1, 3} : Set ℕ))

/- Helper for Proposition 3.22: the chosen phase index forces a unit-sized cosine increment. -/
#check (Weierstrass.one_le_abs_cos_increment :
    ∀ (x : ℝ) (N : ℕ),
    1 ≤
      |Real.cos
            ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) +
              (Weierstrass.phaseIndex x N : ℝ) * Real.pi / 2) -
          Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)|)

/- Helper for Proposition 3.22: the chosen phase index is positive.
Retained privately as Weierstrass.phaseIndex_pos. -/

/- Helper for Proposition 3.22: define the scale `h_N(x) = j_N(x)/(2·32^(N+1))`. -/
#check (Weierstrass.scale : ℝ → ℕ → ℝ)

/- Helper for Proposition 3.22: all chosen scales are positive. -/
#check (Weierstrass.scale_pos :
    ∀ (x : ℝ) (N : ℕ),
    0 < Weierstrass.scale x N)

/- Helper for Proposition 3.22: the chosen phase index is either `1` or `3`.
Retained privately as Weierstrass.phaseIndex_eq_one_or_three. -/

/- Helper for Proposition 3.22: the chosen phase index is at most `3`.
Retained privately as Weierstrass.phaseIndex_le_three. -/

/- Helper for Proposition 3.22: each chosen scale is bounded by `3/(2·32^(N+1))`. -/
#check (Weierstrass.scale_le :
    ∀ (x : ℝ) (N : ℕ),
    Weierstrass.scale x N ≤ (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1)))

/- Helper for Proposition 3.22: the model upper bound `3/(2·32^(N+1))` tends to `0`.
Retained privately as Weierstrass.tendsto_scale_bound. -/

/- Helper for Proposition 3.22: the chosen scales tend to `0`. -/
#check (Weierstrass.tendsto_scale :
    ∀ (x : ℝ),
    Filter.Tendsto (fun N : ℕ => Weierstrass.scale x N)
      Filter.atTop (nhds (0 : ℝ)))

/- Helper for Proposition 3.22: the chosen scales approach `0` through positive values.
Retained privately as Weierstrass.tendsto_scale_right. -/

/- Helper for Proposition 3.22: any real sequence with exponential lower bound
`(8^N ≤ |q_N|)` cannot converge to a finite real limit.
Retained privately as Weierstrass.not_tendsto_of_pow_le_abs. -/

/- Helper for Proposition 3.22: the basic Weierstrass summand at index `n`. -/
#check (Weierstrass.term : ℕ → ℝ → ℝ)

/- Helper for Proposition 3.22: each Weierstrass term sequence is summable at fixed `x`. -/
#check (Weierstrass.summable_term :
    ∀ (x : ℝ),
    Summable (fun n : ℕ => Weierstrass.term n x))

/- Helper for Proposition 3.22: at chosen scale, all modes `n > N` cancel exactly. -/
#check (Weierstrass.cos_shift_eq_of_lt :
    ∀ (x : ℝ) (N n : ℕ), N < n →
    Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * (x + Weierstrass.scale x N)) =
      Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x))

/- Helper for Proposition 3.22: ratio identity `32^(N+1)/4^(N+1)=8^(N+1)`.
Retained privately as Weierstrass.pow_ratio. -/

/- Helper for Proposition 3.22: a single scaled term-difference quotient is bounded by `π·8^(n+1)`. -/
#check (Weierstrass.abs_term_differenceQuotient_le :
    ∀ (n : ℕ) (x h : ℝ), 0 < h →
    |((Weierstrass.term n (x + h) - Weierstrass.term n x) / h)| ≤
      Real.pi * (8 : ℝ) ^ (n + 1))

/- Helper for Proposition 3.22: geometric bound for the low-frequency remainder weights.
Retained privately as Weierstrass.sum_pow_le. -/

/- Helper for Proposition 3.22: coefficient/scale algebra at phase index `j`.
Retained privately as Weierstrass.coeff_div_scale. -/

/- Helper for Proposition 3.22: split the chosen-scale difference quotient into dominant
`n = N` term and low-frequency remainder (`n < N`).
Retained privately as Weierstrass.differenceQuotient_split. -/

/- Helper for Proposition 3.22: the dominant (`n = N`) increment has size at least
`(16/3)·8^N` at the chosen scale.
Retained privately as Weierstrass.dominant_term_lower_bound. -/

/- Helper for Proposition 3.22: the low-frequency remainder (`n < N`) is bounded by
`(8π/7)·8^N` at the chosen scale.
Retained privately as Weierstrass.remainder_bound. -/

/- Helper for Proposition 3.22: the chosen-scale difference quotients have exponential
lower bound. -/
#check (Weierstrass.pow_le_abs_differenceQuotient :
    ∀ (x : ℝ),
    ∀ N : ℕ,
      (8 : ℝ) ^ N ≤
        |(Weierstrass.function (x + Weierstrass.scale x N) -
            Weierstrass.function x) /
          Weierstrass.scale x N|)

/- Helper for Proposition 3.22: chosen-scale difference quotients do not converge
to any finite limit.
Retained privately as Weierstrass.not_tendsto_differenceQuotient. -/

/- Helper for Proposition 3.22: differentiability at `x` implies convergence of chosen-scale
difference quotients to some finite real limit.
Retained privately as Weierstrass.tendsto_differenceQuotient_of_differentiableAt. -/

/- Proposition 3.22: the Weierstrass function `f` of Definition 3.11 is nowhere
differentiable on `ℝ`, i.e., for every `x ∈ ℝ` the limit
`lim_{h→0} (f(x+h)-f(x))/h` does not exist. -/
#check (Weierstrass.not_differentiableAt :
    ∀ x : ℝ, ¬ DifferentiableAt ℝ Weierstrass.function x)

end Section07
end Chap03
