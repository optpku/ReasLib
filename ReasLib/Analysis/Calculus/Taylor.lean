/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import ReasLib.Analysis.Calculus.LineMap
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Taylor expansions and quantitative remainders

For a real-valued function on a real Hilbert space, Taylor expansion along
a segment expresses the error of the linear approximation as half the
Hessian quadratic form at an intermediate point. For functions of one
real variable, the module defines the Taylor polynomial and gives the
Lagrange remainder at arbitrary finite order. It also bounds the error of
a scalar quadratic approximation using the oscillation of the second
derivative.

For a twice continuously differentiable function on an open convex subset
of a real normed space, a Hessian Lipschitz bound with constant `γ` relative
to the base point yields a quadratic Taylor error of at most
`(γ / 6) * ‖d‖ ^ 3` for a displacement `d` within the domain.
-/

@[expose] public section

open scoped RealInnerProductSpace Gradient

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A twice continuously differentiable real-valued function on an open set containing a
segment has a linear approximation whose exact remainder is half its Hessian quadratic form
at an intermediate point of the segment. -/
theorem linear_approximation_on_segment_with_lagrange_remainder
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x y t)
  have hφ : ContDiffOn ℝ 2 φ (Set.uIcc (0 : ℝ) 1) := by
    -- Restrict `f` to the affine segment so that one-variable Taylor applies on `[0, 1]`.
    simpa [φ] using segmentPullbackContDiffOn (f := f) (x := x) (y := y) hf hsegment
  obtain ⟨θ, hθ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := φ) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := 1) one_ne_zero.symm hφ
  have hθ' : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [Set.uIoo_of_lt zero_lt_one] using hθ
  have hTaylor' :
      φ 1 = φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0 + (1 / 2 : ℝ) * iteratedDeriv 2 φ θ := by
    -- Normalize the one-variable Taylor polynomial of order `1` and solve for `φ 1`.
    have hTaylorNorm' :
        φ 1 - (φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0) = iteratedDeriv 2 φ θ / 2 := by
      simpa [taylorWithinEval_succ, taylor_within_zero_eval, Set.uIcc_of_lt zero_lt_one] using
        hTaylor
    calc
      φ 1 = φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0 + iteratedDeriv 2 φ θ / 2 := by
        linarith [hTaylorNorm']
      _ = φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0
            + (1 / 2 : ℝ) * iteratedDeriv 2 φ θ := by
        ring
  let ξ : E := AffineMap.lineMap x y θ
  have hξ_segment : ξ ∈ segment ℝ x y := by
    -- The Lagrange point on `(0, 1)` corresponds to a point on the geometric segment.
    rw [segment_eq_image_lineMap]
    refine ⟨θ, ⟨le_of_lt hθ'.1, le_of_lt hθ'.2⟩, rfl⟩
  refine ⟨ξ, hξ_segment, ?_⟩
  -- Rewrite the scalar Taylor formula back in terms of `f`, `∇ f`, and the Hessian quadratic form.
  calc
    f y = φ 1 := by
      simp [φ, AffineMap.lineMap_apply_one]
    _ = φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0 + (1 / 2 : ℝ) * iteratedDeriv 2 φ θ := hTaylor'
    _ = f x + inner ℝ (∇ f x) (y - x) + (1 / 2 : ℝ) * iteratedDeriv 2 φ θ := by
      rw [segmentPullbackDerivWithinZero (hU_open := hU_open) (hf := hf) (hsegment := hsegment)]
      simp [φ, AffineMap.lineMap_apply_zero]
    _ = f x + inner ℝ (∇ f x) (y - x)
          + (1 / 2 : ℝ)
              * bilinearIteratedFDerivTwo ℝ f
                  (AffineMap.lineMap x y θ) (y - x) (y - x) := by
      rw [segmentPullbackIteratedDerivTwo
        (hU_open := hU_open) (hf := hf) (hsegment := hsegment) (ht := hθ)]
    _ = f x + inner ℝ (∇ f x) (y - x)
          + (1 / 2 : ℝ)
              * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
      simp [ξ]

end

section

variable {n : ℕ}

/-- A twice continuously differentiable real-valued function on an open set containing a
Euclidean ball has, at every point in the ball, a linear approximation with Lagrange remainder
given by its bilinear Hessian at a point on the segment from the center. -/
theorem linear_approximation_with_lagrange_remainder
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : (EuclideanSpace ℝ (Fin n)) → ℝ} {x y : (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hball : Metric.ball x r ⊆ U)
    (hy : y ∈ Metric.ball x r) :
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
  apply linear_approximation_on_segment_with_lagrange_remainder hU_open hf
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy)
  exact ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy).trans hball

end

section

open Set

/-- The Taylor polynomial of order `n` at `x0` is the finite sum of the ordinary
iterated derivatives at `x0`, divided by their factorials and multiplied by powers of `X - x0`. -/
noncomputable def taylorPolynomial (f : ℝ → ℝ) (x0 : ℝ) (n : ℕ) :
    Polynomial ℝ :=
  Finset.sum (Finset.range (n + 1)) fun k =>
    Polynomial.C ((iteratedDeriv k f x0) / (Nat.factorial k)) *
      (Polynomial.X - Polynomial.C x0) ^ k

/-- For `x0 < x`, if `f` is `C^(n+1)` at `x0`, its Taylor evaluation within
`[x0, x]` equals the evaluation of its ordinary-derivative Taylor polynomial. -/
lemma taylorWithinEval_eq_taylorPolynomial {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x0 < x) (hcontAt : ContDiffAt ℝ (n + 1) f x0) :
    taylorWithinEval f n (Set.Icc x0 x) x0 x =
      (taylorPolynomial f x0 n).eval x := by
  classical
  have huniq : UniqueDiffOn ℝ (Set.Icc x0 x) := uniqueDiffOn_Icc hx0x
  have hx0mem : x0 ∈ Set.Icc x0 x := ⟨le_rfl, le_of_lt hx0x⟩
  have hderiv_eq :
      ∀ k ∈ Finset.range (n + 1),
        iteratedDerivWithin k f (Set.Icc x0 x) x0 = iteratedDeriv k f x0 := by
    intro k hk
    have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hcontAt' : ContDiffAt ℝ k f x0 :=
      hcontAt.of_le (by exact_mod_cast Nat.le_trans hk_le (Nat.le_succ n))
    exact iteratedDerivWithin_eq_iteratedDeriv huniq hcontAt' hx0mem
  have htaylor :
      taylorWithinEval f n (Set.Icc x0 x) x0 x =
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * (x - x0) ^ k) • iteratedDeriv k f x0 := by
    classical
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * (x - x0) ^ k) •
            iteratedDerivWithin k f (Set.Icc x0 x) x0 =
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.factorial k : ℝ)⁻¹ * (x - x0) ^ k) • iteratedDeriv k f x0 := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp [hderiv_eq k hk]
    simpa [taylor_within_apply] using hsum
  have hpoly :
      (taylorPolynomial f x0 n).eval x =
        ∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * (x - x0) ^ k) • iteratedDeriv k f x0 := by
    classical
    simp [taylorPolynomial, Polynomial.eval_finsetSum, smul_eq_mul, div_eq_mul_inv,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, mul_comm, mul_assoc]
  exact htaylor.trans hpoly.symm

/-- A function that is `C^(n+1)` on `[x0, x]` and at `x0`, with `x0 < x`,
has a Taylor polynomial expansion at `x` with a Lagrange remainder at a point in `[x0, x]`. -/
lemma taylor_with_remainder_pos {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x0 < x) (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x))
    (hcontAt : ContDiffAt ℝ (n + 1) f x0) :
    ∃ c ∈ Set.Icc x0 x,
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1) := by
  classical
  have hcont' : ContDiffOn ℝ (n + 1) f (Set.uIcc x0 x) := by
    simpa [Set.uIcc_of_lt hx0x] using hcont
  rcases taylor_mean_remainder_lagrange_iteratedDeriv hx0x.ne hcont' with ⟨c, hc, hceq⟩
  have hpoly := taylorWithinEval_eq_taylorPolynomial (n := n) hx0x hcontAt
  have hc' : c ∈ Set.Ioo x0 x := by
    simpa [Set.uIoo_of_lt hx0x] using hc
  have hcIcc : c ∈ Set.Icc x0 x := Set.Ioo_subset_Icc_self hc'
  have hceq' :
      f x =
        taylorWithinEval f n (Set.Icc x0 x) x0 x +
          iteratedDeriv (n + 1) f c * (x - x0) ^ (n + 1) /
            (Nat.factorial (n + 1)) := by
    have h := eq_add_of_sub_eq hceq
    simpa [Set.uIcc_of_lt hx0x, add_comm] using h
  refine ⟨c, hcIcc, ?_⟩
  calc
    f x =
        taylorWithinEval f n (Set.Icc x0 x) x0 x +
          iteratedDeriv (n + 1) f c * (x - x0) ^ (n + 1) /
            (Nat.factorial (n + 1)) := hceq'
    _ =
        (taylorPolynomial f x0 n).eval x +
          iteratedDeriv (n + 1) f c * (x - x0) ^ (n + 1) /
            (Nat.factorial (n + 1)) := by
      simp [hpoly]
    _ =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1) := by
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- A function that is `C^(n+1)` on `[x, x0]` and at `x0`, with `x < x0`,
has a Taylor polynomial expansion at `x` with a Lagrange remainder at a point in `[x, x0]`. -/
lemma taylor_with_remainder_neg {f : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}
    (hx0x : x < x0) (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x x0))
    (hcontAt : ContDiffAt ℝ (n + 1) f x0) :
    ∃ c ∈ Set.Icc x x0,
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1) := by
  classical
  let g : ℝ → ℝ := fun t => f (-t)
  have hxneg : -x0 < -x := by linarith
  have hmaps : Set.MapsTo (fun t : ℝ => -t) (Set.Icc (-x0) (-x)) (Set.Icc x x0) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hcont_neg : ContDiffOn ℝ (n + 1) g (Set.Icc (-x0) (-x)) :=
    hcont.comp (contDiff_neg.contDiffOn) hmaps
  have hcontAt_neg : ContDiffAt ℝ (n + 1) g (-x0) :=
    by
      have houter : ContDiffAt ℝ (n + 1) f (-(-x0)) := by
        simpa [neg_neg] using hcontAt
      simpa [g] using! houter.comp (-x0) (by simpa using contDiff_neg.contDiffAt)
  obtain ⟨c, hc, hceq⟩ :=
    taylor_with_remainder_pos (f := g) (x0 := -x0) (x := -x) (n := n)
      hxneg hcont_neg hcontAt_neg
  have hc' : -c ∈ Set.Icc x x0 := by
    have hcIcc : c ∈ Set.Icc (-x0) (-x) := hc
    constructor <;> linarith [hcIcc.1, hcIcc.2]
  have hpow :
      ∀ k, ((-x) - (-x0)) ^ k = (-1 : ℝ) ^ k * (x - x0) ^ k := by
    intro k
    have hx : (-x) - (-x0) = (-1 : ℝ) * (x - x0) := by ring
    calc
      ((-x) - (-x0)) ^ k = ((-1 : ℝ) * (x - x0)) ^ k := by simp [hx]
      _ = (-1 : ℝ) ^ k * (x - x0) ^ k := by
        simpa [mul_comm] using (mul_pow (-1 : ℝ) (x - x0) k)
  have hpoly :
      (taylorPolynomial g (-x0) n).eval (-x) =
        (taylorPolynomial f x0 n).eval x := by
    classical
    have hrewrite :
        ∀ k, iteratedDeriv k g (-x0) = (-1 : ℝ) ^ k * iteratedDeriv k f x0 := by
      intro k
      simp [g, iteratedDeriv_comp_neg, smul_eq_mul]
    simp [taylorPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      div_eq_mul_inv]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hderiv := hrewrite k
    have hpow' : (-x + x0) ^ k = (-1 : ℝ) ^ k * (x - x0) ^ k := by
      have hx : (-x) - (-x0) = -x + x0 := by ring
      calc
        (-x + x0) ^ k = ((-x) - (-x0)) ^ k := by simp [hx]
        _ = (-1 : ℝ) ^ k * (x - x0) ^ k := hpow k
    calc
      (iteratedDeriv k g (-x0) * (Nat.factorial k : ℝ)⁻¹) *
          (-x + x0) ^ k =
          ((-1 : ℝ) ^ k * iteratedDeriv k f x0 * (Nat.factorial k : ℝ)⁻¹) *
            ((-1 : ℝ) ^ k * (x - x0) ^ k) := by
        simp [hderiv, hpow']
      _ =
          (-1 : ℝ) ^ (2 * k) *
            (iteratedDeriv k f x0 * (Nat.factorial k : ℝ)⁻¹ * (x - x0) ^ k) := by
        ring
      _ =
          iteratedDeriv k f x0 * (Nat.factorial k : ℝ)⁻¹ * (x - x0) ^ k := by
        have hsign : (-1 : ℝ) ^ (2 * k) = (1 : ℝ) := by
          calc
            (-1 : ℝ) ^ (2 * k) = ((-1 : ℝ) ^ 2) ^ k := by
              simp [pow_mul]
            _ = (1 : ℝ) := by simp
        simp [hsign]
  have hiter :
      iteratedDeriv (n + 1) g c =
        (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f (-c) := by
    simp [g, iteratedDeriv_comp_neg, smul_eq_mul]
  have hpow_succ :
      ((-x) - (-x0)) ^ (n + 1) =
        (-1 : ℝ) ^ (n + 1) * (x - x0) ^ (n + 1) :=
    hpow (n + 1)
  have hsign : (-1 : ℝ) ^ (2 * (n + 1)) = (1 : ℝ) := by
    calc
      (-1 : ℝ) ^ (2 * (n + 1)) = ((-1 : ℝ) ^ 2) ^ (n + 1) := by
        simp [pow_mul]
      _ = (1 : ℝ) := by simp
  have hterm :
      iteratedDeriv (n + 1) g c / Nat.factorial (n + 1) *
          (-x + x0) ^ (n + 1) =
        iteratedDeriv (n + 1) f (-c) / Nat.factorial (n + 1) *
          (x - x0) ^ (n + 1) := by
    have hpow' : (-x + x0) ^ (n + 1) =
        (-1 : ℝ) ^ (n + 1) * (x - x0) ^ (n + 1) := by
      have hx : (-x) - (-x0) = -x + x0 := by ring
      calc
        (-x + x0) ^ (n + 1) = ((-x) - (-x0)) ^ (n + 1) := by simp [hx]
        _ = (-1 : ℝ) ^ (n + 1) * (x - x0) ^ (n + 1) := hpow_succ
    calc
      iteratedDeriv (n + 1) g c / Nat.factorial (n + 1) *
          (-x + x0) ^ (n + 1)
          = ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f (-c)) /
              Nat.factorial (n + 1) *
            ((-1 : ℝ) ^ (n + 1) * (x - x0) ^ (n + 1)) := by
            simp [hiter, hpow', div_eq_mul_inv]
      _ =
          ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
            (iteratedDeriv (n + 1) f (-c) / Nat.factorial (n + 1) *
              (x - x0) ^ (n + 1)) := by
        ring
      _ =
          iteratedDeriv (n + 1) f (-c) / Nat.factorial (n + 1) *
            (x - x0) ^ (n + 1) := by
        have hsign' : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = (1 : ℝ) := by
          calc
            (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)
                = (-1 : ℝ) ^ ((n + 1) + (n + 1)) := by
                  simpa using (pow_add (-1 : ℝ) (n + 1) (n + 1)).symm
            _ = (-1 : ℝ) ^ (2 * (n + 1)) := by ring
            _ = (1 : ℝ) := hsign
        simp [hsign', div_eq_mul_inv]
  have hxg : g (-x) = f x := by simp [g]
  refine ⟨-c, hc', ?_⟩
  calc
    f x =
        (taylorPolynomial g (-x0) n).eval (-x) +
          iteratedDeriv (n + 1) g c / Nat.factorial (n + 1) *
            ((-x) - (-x0)) ^ (n + 1) := by
      simpa [hxg] using hceq
    _ =
        (taylorPolynomial g (-x0) n).eval (-x) +
          iteratedDeriv (n + 1) g c / Nat.factorial (n + 1) *
            (-x + x0) ^ (n + 1) := by
      have hx : (-x) - (-x0) = -x + x0 := by ring
      simp [hx]
    _ =
        (taylorPolynomial f x0 n).eval x +
          iteratedDeriv (n + 1) f (-c) / Nat.factorial (n + 1) *
            (x - x0) ^ (n + 1) := by
      simp [hpoly, hterm]

/-- If `f` is `C^(n+1)` on `[a, b]`, `x0` is in `(a, b)`, and `x` is a
distinct point of `[a, b]`, then its Taylor expansion at `x0`, evaluated at `x`, has a
Lagrange remainder at a point of the closed interval between `x0` and `x`. -/
theorem taylor_with_remainder {f : ℝ → ℝ} {a b x0 x : ℝ} {n : ℕ}
    (hx0 : x0 ∈ Set.Ioo a b) (hx : x ∈ Set.Icc a b) (hx0x : x0 ≠ x)
    (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc (min x0 x) (max x0 x),
      f x =
        (taylorPolynomial f x0 n).eval x +
          (iteratedDeriv (n + 1) f c) / (Nat.factorial (n + 1)) *
            (x - x0) ^ (n + 1) := by
  classical
  have hx0Icc : x0 ∈ Set.Icc a b := ⟨le_of_lt hx0.1, le_of_lt hx0.2⟩
  have hcontAt :
      ContDiffAt ℝ (n + 1) f x0 :=
    (contDiffWithinAt_iff_contDiffAt (Icc_mem_nhds hx0.1 hx0.2)).1 (hcont x0 hx0Icc)
  rcases lt_or_gt_of_ne hx0x with hlt | hgt
  · -- case `x0 < x`
    have hsubset : Set.Icc x0 x ⊆ Set.Icc a b := by
      intro y hy
      have hx_le : x ≤ b := hx.2
      have ha_le : a ≤ x0 := hx0Icc.1
      exact ⟨le_trans ha_le hy.1, le_trans hy.2 hx_le⟩
    have hcont' : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x) := hcont.mono hsubset
    obtain ⟨c, hc, hceq⟩ := taylor_with_remainder_pos hlt hcont' hcontAt
    refine ⟨c, ?_, hceq⟩
    have hmin : min x0 x = x0 := min_eq_left (le_of_lt hlt)
    have hmax : max x0 x = x := max_eq_right (le_of_lt hlt)
    simpa [hmin, hmax] using hc
  · -- case `x < x0`
    have hsubset : Set.Icc x x0 ⊆ Set.Icc a b := by
      intro y hy
      have ha : a ≤ x := hx.1
      have hb : x0 ≤ b := hx0Icc.2
      exact ⟨le_trans ha hy.1, le_trans hy.2 hb⟩
    have hcont' : ContDiffOn ℝ (n + 1) f (Set.Icc x x0) := hcont.mono hsubset
    obtain ⟨c, hc, hceq⟩ := taylor_with_remainder_neg hgt hcont' hcontAt
    refine ⟨c, ?_, hceq⟩
    have hmin : min x0 x = x := min_eq_right (le_of_lt hgt)
    have hmax : max x0 x = x0 := max_eq_left (le_of_lt hgt)
    simpa [hmin, hmax] using hc

end

/-- The scalar left-point Taylor remainder is controlled by the
oscillation of the second derivative on the segment between the endpoints. -/
lemma leftpointTaylorIncrementError_le
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    (hosc :
      ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc a b,
        |iteratedDeriv 2 F x - iteratedDeriv 2 F y| ≤ ε) :
    |F b - F a - deriv F a * (b - a) -
        ((1 : ℝ) / 2) * iteratedDeriv 2 F a * (b - a) ^ 2| ≤
      ε * (b - a) ^ 2 := by
  by_cases hlt : a < b
  · obtain ⟨ξ, hξ, hTaylor⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv
        (f := F) (x₀ := a) (x := b) (n := 1) hlt.ne hF.contDiffOn
    rw [Set.uIoo_of_le hab] at hξ
    rw [Set.uIcc_of_le hab] at hTaylor
    have hTaylor' :
        F b - F a - deriv F a * (b - a) =
          iteratedDeriv 2 F ξ * (b - a) ^ 2 / 2 := by
      -- Proof comment: rewrite the first-order Taylor polynomial at `a` through the ordinary
      -- derivative of `F`.
      have hTaylorEval :
          taylorWithinEval F 1 (Set.Icc a b) a b = F a + deriv F a * (b - a) := by
        rw [taylorWithinEval_succ, taylor_within_zero_eval]
        have hderivWithin :
            derivWithin F (Set.Icc a b) a = deriv F a := by
          exact
            (hF.differentiable (by norm_num) a).derivWithin
              ((uniqueDiffOn_Icc hlt).uniqueDiffWithinAt ⟨le_rfl, hab⟩)
        rw [iteratedDerivWithin_one, hderivWithin, smul_eq_mul]
        ring_nf
      rw [hTaylorEval] at hTaylor
      norm_num at hTaylor ⊢
      linarith
    have hξ_mem : ξ ∈ Set.uIcc a b := by
      simpa [Set.uIcc_of_le hab] using (show ξ ∈ Set.Icc a b from ⟨hξ.1.le, hξ.2.le⟩)
    have ha_mem : a ∈ Set.uIcc a b := by
      simpa [Set.uIcc_of_le hab] using (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    have hmain :
        F b - F a - deriv F a * (b - a) -
            ((1 : ℝ) / 2) * iteratedDeriv 2 F a * (b - a) ^ 2 =
          (iteratedDeriv 2 F ξ - iteratedDeriv 2 F a) * (b - a) ^ 2 / 2 := by
      linarith
    calc
      |F b - F a - deriv F a * (b - a) -
          ((1 : ℝ) / 2) * iteratedDeriv 2 F a * (b - a) ^ 2|
          = |(iteratedDeriv 2 F ξ - iteratedDeriv 2 F a) * (b - a) ^ 2 / 2| := by
              rw [hmain]
      _ = |iteratedDeriv 2 F ξ - iteratedDeriv 2 F a| * (b - a) ^ 2 / 2 := by
            rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (b - a))]
            ring_nf
      _ ≤ ε * (b - a) ^ 2 := by
            have hbound : |iteratedDeriv 2 F ξ - iteratedDeriv 2 F a| ≤ ε :=
              hosc ξ hξ_mem a ha_mem
            have hsq_nonneg : 0 ≤ (b - a) ^ 2 := sq_nonneg (b - a)
            nlinarith
  · have hab_eq : a = b := le_antisymm hab (not_lt.mp hlt)
    subst hab_eq
    simp
