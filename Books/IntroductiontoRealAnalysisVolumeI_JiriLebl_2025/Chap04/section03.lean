module

public import ReasLib.Analysis.Calculus.Taylor
public import ReasLib.Analysis.Calculus.IteratedDeriv
public import ReasLib.Analysis.Real.Interval
public import ReasLib.Analysis.Calculus.DerivativeTest
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

@[expose] public section

/- Definition 4.3.1: The Taylor polynomial at `x0` is the finite sum of its ordinary
iterated derivatives divided by factorials, multiplied by powers of `X - x0`. -/
#check (taylorPolynomial : (ℝ → ℝ) → ℝ → ℕ → Polynomial ℝ)

/- iteratedDerivWithin_eq_iteratedDeriv_Icc. On an interior point of `Icc x₀ x`, within-iterated derivatives agree with ordinary ones. -/
#check (iteratedDerivWithin_eq_iteratedDeriv_Icc : ∀ {f : ℝ → ℝ} {x0 x c : ℝ} {k n : ℕ}, x0 < x → c ∈ Set.Ioo x0 x → ContDiffOn ℝ (n + 1) f (Set.Icc x0 x) → k ≤ n + 1 → iteratedDerivWithin k f (Set.Icc x0 x) c = iteratedDeriv k f c)

/- taylorWithinEval_eq_taylorPolynomial: For `x0 < x`, if `f` is `C^(n+1)` at `x0`, its Taylor evaluation within
`[x0, x]` equals the evaluation of its ordinary-derivative Taylor polynomial. -/
#check (taylorWithinEval_eq_taylorPolynomial : ∀ {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x0 < x) (hcontAt : ContDiffAt ℝ (n + 1) f x0),
    taylorWithinEval f n (Set.Icc x0 x) x0 x =
      (taylorPolynomial f x0 n).eval x)

/- taylor_with_remainder_pos: A function that is `C^(n+1)` on `[x0, x]` and at `x0`, with `x0 < x`,
has a Taylor polynomial expansion at `x` with a Lagrange remainder at a point in `[x0, x]`. -/
#check (taylor_with_remainder_pos : ∀ {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x0 < x) (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x))
    (hcontAt : ContDiffAt ℝ (n + 1) f x0),
    ∃ c ∈ Set.Icc x0 x,
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1))

/- taylor_with_remainder_neg: A function that is `C^(n+1)` on `[x, x0]` and at `x0`, with `x < x0`,
has a Taylor polynomial expansion at `x` with a Lagrange remainder at a point in `[x, x0]`. -/
#check (taylor_with_remainder_neg : ∀ {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x < x0) (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x x0))
    (hcontAt : ContDiffAt ℝ (n + 1) f x0),
    ∃ c ∈ Set.Icc x x0,
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1))

/- Theorem 4.3.2 (Taylor): If `f` is `C^(n+1)` on `[a, b]`, `x0` is in `(a, b)`, and `x` is a
distinct point of `[a, b]`, then its Taylor expansion at `x0`, evaluated at `x`, has a
Lagrange remainder at a point of the closed interval between `x0` and `x`. -/
#check (taylor_with_remainder : ∀ {f : ℝ → ℝ} {a b x0 x : ℝ} {n : ℕ}
    (hx0 : x0 ∈ Set.Ioo a b) (hx : x ∈ Set.Icc a b) (hx0x : x0 ≠ x)
    (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc a b)),
    ∃ c ∈ Set.Icc (min x0 x) (max x0 x),
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1))

/- abs_sub_le_of_mem_interval: A point between the endpoints is no farther from
`x0` than the other endpoint. By endpoint commutativity, `Set.uIcc x0 x` equals the
original interval `Set.Icc (min x x0) (max x x0)`. -/
#check (Set.abs_sub_left_of_mem_uIcc : ∀ {x0 x y : ℝ},
  y ∈ Set.uIcc x0 x → |y - x0| ≤ |x - x0|)

/- interval_subset_Ioo_of_abs_sub_lt: If the distance to `x0` is smaller than
its distance to either endpoint, the closed interval between the points lies in `(a, b)`. -/
#check (interval_subset_Ioo_of_abs_sub_lt : ∀ {a b x0 x : ℝ}
    (hx0 : x0 ∈ Set.Ioo a b)
    (hx : |x - x0| < min (x0 - a) (b - x0)),
    Set.Icc (min x x0) (max x x0) ⊆ Set.Ioo a b)

/- Proposition 4.3.3 (Second derivative test): A positive second derivative and
a vanishing first derivative at an interior point give a strict relative minimum. -/
#check (second_derivative_test : ∀ {f : ℝ → ℝ} {a b x0 : ℝ}
    (hx0 : x0 ∈ Set.Ioo a b) (hcont : ContDiffOn ℝ 2 f (Set.Ioo a b))
    (hderiv_zero : deriv f x0 = 0) (hpos : deriv (deriv f) x0 > 0),
    ∃ ε > 0, ∀ {x}, x ∈ Set.Ioo a b → x ≠ x0 → |x - x0| < ε → f x0 < f x)
