import Analysis2_Tao_2022.Chap04.section02_part2
import ReasLib.Algebra.Factorial
import ReasLib.Algebra.Binomial
import ReasLib.Analysis.Calculus.IteratedDeriv
import ReasLib.Analysis.SpecificLimits.GeometricSeries
import ReasLib.Analysis.Real.Interval
import ReasLib.Analysis.Analytic.RealPowerSeries


open Classical

section Chap04
section Section02

/- Helper for Proposition 4.2.6: smoothness of the shifted monomial with
constant factor.
Historical declaration: helperForProposition_4_2_6_contDiff_shiftedMonomial_constMul.
Its proof is now supplied by the canonical ContDiff.mul, ContDiff.sub, and ContDiff.pow APIs. -/

/- Helper for Proposition 4.2.6: explicit iterated derivative formula for
`(x - a)^n` with falling-product coefficient.
Historical declaration: helperForProposition_4_2_6_iteratedDeriv_shiftedMonomial_fallingProd. -/
#check (ReasLib.iteratedDeriv_sub_pow :
  ∀ (n k : ℕ) (a x : ℝ),
    iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x =
      Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k))

/- Helper for Proposition 4.2.6: pull the constant factor `c` out of
iterated derivatives of the shifted monomial.
Historical declaration: helperForProposition_4_2_6_iteratedDeriv_constMul_shiftedMonomial_fallingProd. -/
#check (ReasLib.iteratedDeriv_const_mul_sub_pow :
  ∀ (n k : ℕ) (a c x : ℝ),
    iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
      c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)))

/- Helper for Proposition 4.2.6: convert the falling-product coefficient
to the factorial-ratio coefficient when `k ≤ n`.
Historical declaration: helperForProposition_4_2_6_fallingProd_eq_factorialRatio. -/
#check (ReasLib.prod_range_sub_natCast_eq_factorial_div :
  ∀ (n : ℕ) {k : ℕ} (hk : k ≤ n),
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) =
      (Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ))

/- Helper for Proposition 4.2.6: the falling-product coefficient vanishes
when `k > n`.
Historical declaration: helperForProposition_4_2_6_fallingProd_eq_zero_of_lt. -/
#check (ReasLib.prod_range_sub_natCast_eq_zero :
  ∀ (n : ℕ) {k : ℕ} (hnk : n < k),
    Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) = 0)

/- Proposition 4.2.6: let `n : ℕ` and `a c : ℝ`, and define
`f(x) = c * (x - a)^n`. Then `f` is infinitely differentiable on `ℝ`.
Moreover, for every `k` with `k ≤ n`,
`iteratedDeriv k f x = c * (n! / (n-k)!) * (x-a)^(n-k)` for all `x : ℝ`,
and for every `k > n`, `iteratedDeriv k f x = 0` for all `x : ℝ`.
Historical declaration: iteratedDeriv_monomial_shifted_const_mul. -/
#check (ReasLib.iteratedDeriv_const_mul_sub_pow_spec :
  ∀ (n : ℕ) (a c : ℝ),
    ContDiff ℝ ⊤ (fun x : ℝ => c * (x - a) ^ n) ∧
      (∀ k : ℕ, k ≤ n →
        ∀ x : ℝ,
          iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
            c * ((Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (x - a) ^ (n - k)) ∧
      (∀ k : ℕ, n < k →
        ∀ x : ℝ,
          iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x = 0))

/-- Proposition 4.2.7: let a, b ∈ ℝ and n ≥ 0 be an integer. Then for every x ∈ ℝ,
(x - a)^n = ∑_{m=0}^n (n! / (m!(n-m)!)) (b - a)^(n-m) (x - b)^m. -/
theorem shiftedPower_eq_sum_factorial_ratio_mul_shiftedPowers
    (a b : ℝ) (n : ℕ) (x : ℝ) :
    (x - a) ^ n =
      Finset.sum (Finset.range (n + 1))
        (fun m =>
          ((Nat.factorial n : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
            (b - a) ^ (n - m) * (x - b) ^ m) := by
  exact ReasLib.sub_pow_eq_sum_factorial_div a b n x

/- Helper for Proposition 4.2.8: convert `|x| < r` with `r > 0` into
the geometric-series ratio bound `|x / r| < 1`.
Historical declaration: helperForProposition_4_2_8_absRatio_lt_one.
Its proof is now supplied by the corresponding shared proof, with its elementary argument inlined. -/

/- Helper for Proposition 4.2.8: rewrite powers of `x / r` into
`x^n * (r⁻¹)^n`.
Historical declaration: helperForProposition_4_2_8_geometricRatioPow_rewrite.
Its proof is now supplied by the corresponding shared proof, with its elementary argument inlined. -/

/- Helper for Proposition 4.2.8: identify the scaled rational expression with
the closed form of the geometric series.
Historical declaration: helperForProposition_4_2_8_scaledFraction_eq_geometricClosedForm.
Its proof is now supplied by ReasLib.scaledGeometric_closedForm (private). -/

/- Proposition 4.2.8: if `r > 0` and `|x| < r`, then
`r / (r - x) = ∑' n = 0..∞, x^n r^{-n}`.
Historical declaration: scaledGeometricSeries_tsum_eq_r_div_r_sub. -/
#check (ReasLib.scaledGeometricSeries_tsum :
  ∀ (r x : ℝ) (hr : 0 < r) (hx : |x| < r),
    r / (r - x) = ∑' n : ℕ, x ^ n * (r⁻¹) ^ n)

/- Helper for Proposition 4.2.9: rewrite the factorial-ratio summand into a
constant multiple of the standard choose-geometric term.
Historical declaration: helperForProposition_4_2_9_factorialRatioTerm_eq_scaledChooseGeometricTerm.
Its proof is now supplied by ReasLib.scaledGeometric_factorialTerm (private). -/

/- Helper for Proposition 4.2.9: rewrite the left-hand side as the scaled
closed form matching the choose-geometric generating function.
Historical declaration: helperForProposition_4_2_9_lhs_eq_scaledClosedForm.
Its proof is now supplied by ReasLib.scaledGeometric_higherClosedForm (private). -/

/- Helper for Proposition 4.2.9: evaluate the reindexed factorial-ratio series
as the same scaled closed form.
Historical declaration: helperForProposition_4_2_9_tsum_targetTerm_eq_scaledClosedForm.
Its proof is now supplied by ReasLib.scaledGeometric_tsum_closedForm (private). -/

/- Helper for Proposition 4.2.9: absolute convergence of the reindexed
factorial-ratio series for `|x| < r`.
Historical declaration: helperForProposition_4_2_9_summable_abs_targetTerm. -/
#check (ReasLib.summable_abs_scaledGeometricSeries :
  ∀ (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r),
    Summable
      (fun n : ℕ =>
        |((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)|))

/-- Proposition 4.2.9: if `r > 0`, `m : ℕ`, and `|x| < r`, then
`r / (r - x)^(m+1)` equals the binomial-coefficient power series, written in the
reindexed form `∑' n, ((n+m)!/(m!n!)) x^n r^{-(n+m)}` (equivalent to summing from
`n = m`); moreover this series converges absolutely for every such `x`. -/
theorem scaledGeometricSeries_higherDerivative_tsum_and_absConvergence
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) ^ (m + 1) =
        ∑' n : ℕ,
          ((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            x ^ n * (r⁻¹) ^ (n + m) ∧
      Summable
        (fun n : ℕ =>
          |((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            x ^ n * (r⁻¹) ^ (n + m)|) := by
  exact ReasLib.scaledGeometricSeries_tsum_and_summable_abs r x m hr hx

/- Helper for Proposition 4.2.10: if `s > 0` then `(b - s, b + s)` is nonempty.
Historical declaration: helperForProposition_4_2_10_interval_left_right_strict.
Its proof is now supplied by the corresponding shared proof, with its elementary argument inlined. -/

/- Helper for Proposition 4.2.10: inclusion of open intervals yields endpoint bounds.
Historical declaration: helperForProposition_4_2_10_endpoint_bounds_of_Ioo_subset.
Its proof is now supplied by Set.Ioo_subset_Ioo_iff. -/

/- Helper for Proposition 4.2.10: endpoint bounds control center distance by `r - s`.
Historical declaration: helperForProposition_4_2_10_abs_le_radius_subradius. -/
#check (Real.abs_sub_le_sub_of_endpoint_bounds :
  ∀ (a0 b r s : ℝ)
    (hleft : a0 - r ≤ b - s) (hright : b + s ≤ a0 + r),
    |a0 - b| ≤ r - s)

/- Helper for Proposition 4.2.10: a bound by `r - s` improves to a strict bound by `r`.
Historical declaration: helperForProposition_4_2_10_abs_lt_radius_of_subradius_bound.
Its proof is now supplied by the corresponding shared proof, with its elementary argument inlined. -/

/-- Proposition 4.2.10: let `E ⊆ ℝ`, let `a` be an interior point of `E`, and let
`f : E → ℝ` be real analytic at `a` with a power-series expansion
`f(x) = ∑' n, c n * (x-a)^n` converging for all `x ∈ (a-r, a+r)` for some `r > 0`.
If `(b-s, b+s)` with `s > 0` is any open interval contained in `(a-r, a+r)`, then
`|a-b| ≤ r-s`; in particular `|a-b| < r`. -/
theorem center_distance_le_radius_subradius_of_interval_subset
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)) :
    |(a : ℝ) - b| ≤ r - s ∧ |(a : ℝ) - b| < r := by
  exact Real.center_distance_le_sub_of_Ioo_subset (a : ℝ) b r s hs hsub

/- Helper for Proposition 4.2.11: the point `a + (r - ε)` lies in `(a-r, a+r)`
whenever `0 < ε < r`.
Historical declaration: helperForProposition_4_2_11_subradius_point_mem_interval.
Its proof is now supplied by the corresponding shared proof, with its elementary argument inlined. -/

/- Helper for Proposition 4.2.11: evaluating the interval summability hypothesis
at `x = a + (r - ε)` yields summability of `n ↦ c n * (r - ε)^n`.
Historical declaration: helperForProposition_4_2_11_summable_scaled_terms_at_subradius. -/
#check (ReasLib.summable_mul_pow_of_subradius :
  ∀ (a : ℝ) {r ε : ℝ} (c : ℕ → ℝ)
    (hsummable :
      ∀ x ∈ Set.Ioo (a - r) (a + r),
        Summable (fun n : ℕ => c n * (x - a) ^ n))
    (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r),
    Summable (fun n : ℕ => c n * (r - ε) ^ n))

/- Helper for Proposition 4.2.11: every summable real sequence has a uniform
absolute-value bound.
Historical declaration: helperForProposition_4_2_11_exists_abs_bound_of_summable.
Its proof is now supplied by the corresponding shared proof, with its elementary argument inlined. -/

/- Helper for Proposition 4.2.11: from a uniform bound on
`|c n * ρ^n|`, recover a coefficient bound with inverse powers.
Historical declaration: helperForProposition_4_2_11_coeff_bound_from_scaled_bound. -/
#check (ReasLib.abs_coeff_le_mul_inv_pow :
  ∀ (c : ℕ → ℝ) {ρ K : ℝ} (hρ : 0 < ρ)
    (hK : ∀ n : ℕ, |c n * ρ ^ n| ≤ K),
    ∀ n : ℕ, |c n| ≤ K * (ρ⁻¹) ^ n)

/-- Proposition 4.2.11: under the same hypotheses and notation as the preceding
power-series setup, for every `ε` with `0 < ε < r` there exists `C > 0` such that
`|c n| ≤ C * (r - ε)^{-n}` for all integers `n ≥ 0` (encoded with `n : ℕ`). -/
theorem powerSeries_coeff_norm_le_of_subradius
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    (ε : ℝ) (hε0 : 0 < ε) (hεr : ε < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |c n| ≤ C * ((r - ε)⁻¹) ^ n := by
  exact ReasLib.powerSeries_coeff_le_of_subradius (a : ℝ) hr c hsummable ε hε0 hεr

/-- Proposition 4.2.12: under the hypotheses and notation of the local power-series
setup, if `(b-s, b+s) ⊆ (a-r, a+r)` with `s > 0`, then for every `m : ℕ` the shifted
coefficient series
`∑' n, ((n+m)!/(m!n!)) * (b-a)^n * c (n+m)` (equivalently the original sum from
`n = m`) is absolutely convergent; hence the corresponding `d_m` is well-defined. -/
theorem shifted_coeffSeries_absSummable_of_interval_subset
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)) :
    ∀ m : ℕ,
      Summable
        (fun n : ℕ =>
          |((Nat.factorial (n + m) : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
              (b - (a : ℝ)) ^ n * c (n + m)|) := by
  exact ReasLib.summable_abs_shifted_coeff_of_Ioo_subset (a : ℝ) hr c hsummable hs hsub

end Section02
end Chap04
