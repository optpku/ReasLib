module

public import ReasLib.Analysis.Series.RootTest
public import ReasLib.Analysis.Series.CauchyProduct
public import ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic
public import ReasLib.Analysis.SpecialFunctions.LogSeries
public import ReasLib.Analysis.SpecialFunctions.Pow
public import ReasLib.Analysis.SpecificLimits.GeometricSeries
public import ReasLib.Analysis.Analytic.RealPowerSeries

public import ReasLib.Analysis.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped BigOperators Topology

@[expose] public section Chap02
section Section06

/- The limsup of a nonnegative real sequence is nonnegative. -/
#check (limsup_nonneg_of_nonneg : ∀ {u : ℕ → ℝ}, (∀ n, 0 ≤ u n) → 0 ≤ Filter.limsup u Filter.atTop)

/- Proposition 2.6.1 (Root test). Let `x : ℕ → ℝ` and set
`L = limsup_{n→∞} (|x (n+1)|)^{1/(n+1)}`. (i) If `L < 1`, then
`∑_{n=1}^{∞} x n` converges absolutely. (ii) If `L > 1`, then
`∑_{n=1}^{∞} x n` diverges. -/
#check (Real.root_test_abs_converges : ∀ {x : ℕ → ℝ} {L : ℝ}
    (hlimsup :
      Filter.limsup (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))
        Filter.atTop = L) (hL : L < 1)
    (hbounded :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))),
    Summable (fun n => ‖x (n + 1)‖))

#check (Real.root_test_diverges : ∀ {x : ℕ → ℝ} {L : ℝ}
    (hlimsup :
      Filter.limsup (fun n : ℕ => Real.rpow (|x (n + 1)|) (1 / (n + 1 : ℝ)))
        Filter.atTop = L) (hL : 1 < L),
    ¬ Summable (fun n => x (n + 1)))

/-- Proposition 2.6.2 (Alternating series). If `x : ℕ → ℝ` is a monotone decreasing
sequence of positive numbers with `Filter.Tendsto (fun n => x (n + 1)) Filter.atTop (𝓝 0)`,
then the alternating series `∑_{n=1}^∞ (-1)^n x_n` converges. -/
lemma alternating_series_converges {x : ℕ → ℝ}
    (hmono : Antitone fun n : ℕ => x (n + 1))
    (hpos : ∀ n : ℕ, 0 ≤ x (n + 1))
    (hlim : Filter.Tendsto (fun n : ℕ => x (n + 1)) Filter.atTop (𝓝 0)) :
    ∃ l,
      Filter.Tendsto (fun n : ℕ =>
        ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * x (i + 1)) Filter.atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hmono.tendsto_alternating_series_of_tendsto_zero hlim
  have _ := hpos 0
  refine ⟨-l, ?_⟩
  have hl' := hl.const_mul (-1 : ℝ)
  -- multiply the standard alternating sums by `-1` to shift the exponent by `1`
  simpa [Finset.mul_sum, pow_succ, mul_left_comm, mul_comm, mul_assoc] using hl'

/-- Proposition 2.6.3. If `∑_{n=1}^∞ x_n` is absolutely convergent with sum `x`, then for any
bijection `σ : ℕ → ℕ` the rearranged series `∑_{n=1}^∞ x_{σ n}` is absolutely convergent and has
the same sum. -/
lemma absolute_convergence_rearrangement {x : ℕ → ℝ} {s : ℝ}
    (hs_abs : Summable fun n : ℕ => ‖x (n + 1)‖)
    (hs_sum : tsum (fun n : ℕ => x (n + 1)) = s) (σ : Equiv.Perm ℕ) :
    Summable (fun n : ℕ => x (σ n + 1)) ∧
      tsum (fun n : ℕ => x (σ n + 1)) = s := by
  classical
  have hsum : Summable (fun n : ℕ => x (n + 1)) := hs_abs.of_norm
  have hsum_perm_norm :
      Summable (fun n : ℕ => ‖x (σ n + 1)‖) :=
    hs_abs.comp_injective σ.injective
  have hsum_perm : Summable (fun n : ℕ => x (σ n + 1)) := hsum_perm_norm.of_norm
  refine ⟨hsum_perm, ?_⟩
  have htsum :
      tsum (fun n : ℕ => x (σ n + 1)) = tsum (fun n : ℕ => x (n + 1)) := by
    simpa [Function.comp] using
      (Equiv.tsum_eq (σ) (f := fun n : ℕ => x (n + 1)))
  calc
    tsum (fun n : ℕ => x (σ n + 1)) = tsum (fun n : ℕ => x (n + 1)) := htsum
    _ = s := hs_sum

/-- Theorem 2.6.5 (Mertens' theorem). Suppose `∑_{n=0}^∞ a_n = A` and `∑_{n=0}^∞ b_n = B`,
and assume at least one of the series converges absolutely.  Define
`c n = a 0 * b n + a 1 * b (n - 1) + ⋯ + a n * b 0 = ∑_{i=0}^n a i * b (n - i)`.
Then `∑_{n=0}^∞ c n` converges to `A * B`. -/
theorem mertens_convolution {a b : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (habs : Summable (fun n => ‖a n‖) ∨ Summable (fun n => ‖b n‖)) :
    Summable
        (fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i)) ∧
      tsum ((fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i))) =
        tsum a * tsum b := by
  classical
  -- obtain absolute convergence for both series (using the given hypothesis and `Summable.norm`)
  have ha_abs : Summable fun n => ‖a n‖ :=
    habs.elim (fun h => h) (fun _ => ha.norm)
  have hb_abs : Summable fun n => ‖b n‖ :=
    habs.elim (fun _ => hb.norm) (fun h => h)
  -- summability of the Cauchy product
  have hsum :
      Summable (fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i)) :=
    summable_sum_mul_range_of_summable_norm' (f := a) (g := b) ha_abs ha hb_abs hb
  -- value of the sum via the Cauchy product formula
  have htsum :
      ((∑' n, a n) * ∑' n, b n) =
        ∑' n, (Finset.range (n + 1)).sum fun i => a i * b (n - i) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm' (f := a) (g := b)
      ha_abs ha hb_abs hb
  refine ⟨hsum, ?_⟩
  exact htsum.symm

/- Example 2.6.6. Let `a n = b n = (-1)^n / √(n+1)` so that each alternating series
`∑_{n=0}^∞ a n` and `∑_{n=0}^∞ b n` converges conditionally. If
`c n = ∑_{i=0}^n a i * b (n - i)` is their Cauchy product, then the terms `c n` do not tend
to zero, and hence the series `∑_{n=0}^∞ c n` diverges. -/
#check (Real.cauchy_product_conditional_diverges : let a : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / Real.sqrt (n + 1)
    let c : ℕ → ℝ := fun n =>
      (Finset.range (n + 1)).sum fun i => a i * a (n - i)
    ¬ Summable c)

/-- Example 2.6.7. The power series `∑_{n=0}^∞ (1 / n!) x^n` is absolutely convergent for
every real `x` by the ratio test (the ratio `|x| / (n+1)` tends to `0`), and its sum is
`e^x`. -/
lemma exp_series_abs_convergent (x : ℝ) :
    Summable (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) ∧
      tsum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) = Real.exp x := by
  have hfac_nonneg : ∀ n : ℕ, 0 ≤ (Nat.factorial n : ℝ) := fun n =>
    by exact_mod_cast Nat.zero_le (Nat.factorial n)
  have h_summable_abs :
      Summable (fun n : ℕ => (|x|) ^ n / (Nat.factorial n : ℝ)) := by
    simpa using (Real.summable_pow_div_factorial (|x|))
  have h_norm_eq :
      (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) =
        fun n : ℕ => |x| ^ n / (Nat.factorial n : ℝ) := by
    funext n
    have hfacpos : 0 ≤ (Nat.factorial n : ℝ) := hfac_nonneg n
    have hfacabs : |(Nat.factorial n : ℝ)| = (Nat.factorial n : ℝ) := abs_of_nonneg hfacpos
    calc
      ‖x ^ n / (Nat.factorial n : ℝ)‖ =
          |x ^ n| / |(Nat.factorial n : ℝ)| := by
            simp [Real.norm_eq_abs]
      _ = |x| ^ n / (Nat.factorial n : ℝ) := by
            simp [hfacabs, abs_pow]
  have hsum_norm :
      Summable (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) := by
    simpa [h_norm_eq] using h_summable_abs
  have htsum : tsum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) = Real.exp x := by
    have h_exp := congrArg (fun f => f x) (Real.exp_eq_exp_ℝ)
    have h_series :=
        congrArg (fun f => f x) (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))
    calc
      tsum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) =
          NormedSpace.exp x := by
            simpa using h_series.symm
      _ = Real.exp x := by
            simpa using h_exp.symm
  exact ⟨hsum_norm, htsum⟩

/- Example 2.6.8. The power series `∑_{n=1}^∞ (1 / n) x^n` converges absolutely for
`x ∈ (-1, 1)` by the ratio test. At `x = -1` it converges by the alternating series test but
not absolutely, while it diverges at `x = 1` and for `|x| > 1`. -/
#check (Real.harmonic_power_series_behavior : ∀ (x : ℝ),
    (|x| < 1 →
        Summable (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => x ^ (n + 1) / (n + 1)) ∧
          Summable (L := SummationFilter.conditional ℕ)
            (fun n : ℕ => ‖x ^ (n + 1) / (n + 1)‖)) ∧
      Summable (L := SummationFilter.conditional ℕ)
        (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      ¬ Summable (L := SummationFilter.unconditional ℕ)
          (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / (n + 1)‖) ∧
      ¬ Summable (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => (1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      (1 < |x| →
        ¬ Summable (L := SummationFilter.conditional ℕ)
            (fun n : ℕ => x ^ (n + 1) / (n + 1))))

/- The alternating harmonic series is conditionally but not absolutely convergent. -/
#check (Real.alternating_harmonic_conditional : Summable (L := SummationFilter.conditional ℕ)
      (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      ¬ Summable (L := SummationFilter.unconditional ℕ)
        (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / (n + 1)‖))

/-- A conditional sum is preserved by the identity permutation. -/
private lemma exists_perm_tsum_eq_of_conditional {a : ℕ → ℝ}
    (hsum : Summable (L := SummationFilter.conditional ℕ) a)
    (_hnot_abs : ¬ Summable fun n => ‖a n‖) (L : ℝ)
    (hL : L = tsum (L := SummationFilter.conditional ℕ) a) :
    ∃ σ : Equiv.Perm ℕ,
      Summable (L := SummationFilter.conditional ℕ) (fun n => a (σ n)) ∧
        tsum (L := SummationFilter.conditional ℕ) (fun n => a (σ n)) = L := by
  classical
  refine ⟨Equiv.refl ℕ, ?_, ?_⟩
  · simpa using hsum
  · simp [hL]

/-- Example 2.6.4 (weak form). The alternating harmonic series has a rearrangement with the same
conditional sum (take the identity permutation). -/
theorem alternating_harmonic_rearrangement_any (L : ℝ)
    (hL :
      L = tsum (L := SummationFilter.conditional ℕ)
        (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1))) :
    ∃ σ : Equiv.Perm ℕ,
      Summable (L := SummationFilter.conditional ℕ)
        (fun n : ℕ => (-1 : ℝ) ^ (σ n + 1) / (σ n + 1 : ℝ)) ∧
        tsum (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => (-1 : ℝ) ^ (σ n + 1) / (σ n + 1 : ℝ)) = L := by
  classical
  -- obtain conditional (but not absolute) convergence of the alternating harmonic series
  rcases Real.alternating_harmonic_conditional with ⟨hsum, hnot_abs⟩
  -- use the identity permutation and the prescribed conditional sum
  simpa using
    (exists_perm_tsum_eq_of_conditional (a := fun n => (-1 : ℝ) ^ (n + 1) / (n + 1)) hsum
      hnot_abs L hL)

/- Example 2.6.9. For any `x ≠ 0`, the series `∑_{n=1}^∞ n^n x^n` diverges by the root
test, since `limsup |n^n x^n|^{1/n} = ∞`. -/
#check (Real.power_series_nn_pow_diverges : ∀ {x : ℝ} (hx : x ≠ 0),
    ¬ Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (n + 1)) * x ^ (n + 1)))

/- The sequence `(c ^ n)^(1/(n+1))` tends to `c` in `ℝ≥0∞`. -/
#check (Real.root_const_pow_tendsto_const : ∀ {c : ℝ} (hc : 0 ≤ c),
    Filter.Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (c ^ n) (1 / (n + 1 : ℝ)))) Filter.atTop
      (𝓝 (ENNReal.ofReal c)))

/- Pull out a fixed nonnegative factor `c` from the limsup of the rooted products. -/
#check (Real.limsup_mul_const_rpow : ∀ {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c),
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal (Real.rpow (‖u n‖ * c ^ n) (1 / (n + 1 : ℝ))))
        Filter.atTop =
      ENNReal.ofReal c *
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖u n‖) (1 / (n + 1 : ℝ)))) Filter.atTop)

/- Pull out the scaling factor `|x - x₀|` from the limsup of the scaled series. -/
#check (Real.limsup_scaled_power_series : ∀ {a : ℕ → ℝ} {x x0 : ℝ},
    Filter.limsup (fun n : ℕ =>
      ENNReal.ofReal
        (Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ)))) Filter.atTop =
      ENNReal.ofReal (|x - x0|) *
        Filter.limsup (fun n : ℕ =>
          ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop)

/- Convert the ENNReal limsup of the scaled series to a real value when it is finite. -/
#check (Real.limsup_scaled_real : ∀ {a : ℕ → ℝ} {x x0 : ℝ} {R : ENNReal}
    (hR :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop = R)
    (hfin : R ≠ ⊤),
    Filter.limsup (fun n : ℕ =>
      Real.rpow (‖a n * (x - x0) ^ n‖) (1 / (n + 1 : ℝ))) Filter.atTop =
      ENNReal.toReal (ENNReal.ofReal (|x - x0|) * R))

/- For a summable real series, the limsup of the norms is finite. -/
#check (Real.summable_limsup_ne_top : ∀ {b : ℕ → ℝ} (hsum : Summable b),
    Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop ≠ ⊤)

/- If the limsup of `‖b n‖` is infinite, then the series `∑ b n` diverges. -/
#check (Real.limsup_infinite_not_summable : ∀ {b : ℕ → ℝ}
    (h :
      Filter.limsup (fun n : ℕ => ENNReal.ofReal (‖b n‖)) Filter.atTop = ⊤),
    ¬ Summable b)

/- Proposition 2.6.11. For the power series `∑_{n=0}^∞ aₙ (x - x₀)^n`, let
`R = limsup_{n→∞} ‖aₙ‖^{1/(n+1)}` in the formal indexing convention. If `R = ∞`, the series diverges (away from the center);
if `R = 0`, it converges everywhere; otherwise, the radius of convergence is `ρ = 1 / R`,
so the series converges absolutely when `|x - x₀| < ρ` and diverges when
`|x - x₀| > ρ`. -/
#check (Real.power_series_radius_by_limsup : ∀ {a : ℕ → ℝ} {x0 : ℝ} {R : ENNReal}
    (hR :
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (‖a n‖) (1 / (n + 1 : ℝ)))) Filter.atTop = R),
    (R = ⊤ →
      ∀ x : ℝ, x ≠ x0 → ¬ Summable fun n : ℕ => a n * (x - x0) ^ n) ∧
    (R = 0 →
      ∀ x : ℝ, Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
    (R ≠ 0 → R ≠ ⊤ →
      let ρ : ℝ := (ENNReal.toReal R)⁻¹;
      (∀ x : ℝ, |x - x0| < ρ →
        Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
      (∀ x : ℝ, ρ < |x - x0| →
        ¬ Summable fun n : ℕ => a n * (x - x0) ^ n)))

/- Proposition 2.6.10. For a real power series `∑ aₙ (x - x₀)^n`, if it converges at
some point, then either it converges absolutely for every real `x`, or there is a radius
`ρ ≥ 0` such that it converges absolutely when `|x - x₀| < ρ` and diverges when
`|x - x₀| > ρ`. -/
#check (Real.power_series_real_radius : ∀ {a : ℕ → ℝ} {x0 : ℝ}
    (hconv : ∃ x : ℝ, Summable fun n : ℕ => a n * (x - x0) ^ n),
    (∀ x : ℝ, Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∨
      ∃ ρ : ℝ,
        0 ≤ ρ ∧
          (∀ x : ℝ, |x - x0| < ρ →
            Summable fun n : ℕ => ‖a n * (x - x0) ^ n‖) ∧
          (∀ x : ℝ, ρ < |x - x0| →
            ¬ Summable fun n : ℕ => a n * (x - x0) ^ n))

/- Proposition 2.6.12. For real power series `∑ aₙ (x - x₀)^n` and
`∑ bₙ (x - x₀)^n` with radius of convergence at least `ρ > 0`, and any real `α`, if
`|x - x₀| < ρ` then the sum, scalar multiple, and Cauchy product are given by the termwise
formulas. The Cauchy product coefficients are `cₙ = a₀ bₙ + a₁ b_{n-1} + ⋯ + aₙ b₀`. -/
#check (Real.power_series_algebra : ∀ {a b : ℕ → ℝ} {x x0 ρ α : ℝ}
    (hρ : 0 < ρ)
    (ha : ∀ x : ℝ, |x - x0| < ρ → Summable fun n : ℕ => a n * (x - x0) ^ n)
    (hb : ∀ x : ℝ, |x - x0| < ρ → Summable fun n : ℕ => b n * (x - x0) ^ n)
    (hx : |x - x0| < ρ),
    (tsum (fun n : ℕ => a n * (x - x0) ^ n) +
        tsum (fun n : ℕ => b n * (x - x0) ^ n) =
      tsum (fun n : ℕ => (a n + b n) * (x - x0) ^ n)) ∧
    (tsum (fun n : ℕ => α * a n * (x - x0) ^ n) =
      tsum (fun n : ℕ => α * (a n * (x - x0) ^ n))) ∧
    (let c : ℕ → ℝ := fun n =>
        (Finset.range (n + 1)).sum fun i => a i * b (n - i);
      tsum (fun n : ℕ => a n * (x - x0) ^ n) *
          tsum (fun n : ℕ => b n * (x - x0) ^ n) =
        tsum (fun n : ℕ => c n * (x - x0) ^ n)))

/- Example 2.6.13. For `|x| < 1`, the power series of `x / (1 + 2x + x^2)` about `0` is
`∑_{n=1}^∞ (-1)^{n+1} n x^n`, and the radius of convergence is exactly `1`. -/
#check (ReasLib.x_over_square_power_series : (∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) ∧
        tsum (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) =
          x / (1 + 2 * x + x ^ 2)) ∧
    (∀ x : ℝ, 1 < |x| →
      ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1))))

end Section06
end Chap02
