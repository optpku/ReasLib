/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, Xuanzhi Ren
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.PolynomialExp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Exponential growth and polynomial approximation

The ratio of a real polynomial to `exp (c * x)` tends to zero as
`x → +∞` for every positive rate `c`. In particular, the exponential
eventually exceeds the absolute value of the polynomial.

The difference between `exp x` and any polynomial eventually has absolute
value at least `exp x / 2`. Its supremum over the real line is infinite, so
no sequence of polynomials converges uniformly to the exponential on all of
`ℝ`.

## References

* Terence Tao, *Analysis II*, Sections 3.8 and 4.5.
-/

public section

open scoped Topology

/-- At nonnegative `δ`, the quadratic `1 - δ + δ² / 2` bounds `exp (-δ)` from above. -/
private lemma Real.exp_neg_le_one_sub_add_sq_half {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  have hquad : 1 + δ + δ ^ 2 / 2 ≤ Real.exp δ :=
    Real.quadratic_le_exp_of_nonneg hδ
  have hpoly_pos : 0 < 1 + δ + δ ^ 2 / 2 := by
    nlinarith [hδ, sq_nonneg δ]
  have hinv : Real.exp (-δ) ≤ (1 + δ + δ ^ 2 / 2)⁻¹ := by
    rw [Real.exp_neg]
    simpa [one_div] using (one_div_le_one_div_of_le hpoly_pos hquad)
  have hrecip : (1 + δ + δ ^ 2 / 2)⁻¹ ≤ 1 - δ + δ ^ 2 / 2 := by
    refine (inv_le_iff_one_le_mul₀ hpoly_pos).2 ?_
    have hone : 1 ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by
      ring_nf
      nlinarith [sq_nonneg (δ ^ 2)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hone
  -- Compare `exp (-δ)` to the reciprocal quadratic lower bound for `exp δ`.
  exact le_trans hinv hrecip

/-- For a positive real rate c, the ratio of a real polynomial to exp (c * x) tends to zero at positive infinity. -/
public lemma Polynomial.tendsto_div_exp_mul_atTop
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => P.eval x / Real.exp (c * x)) Filter.atTop (nhds 0) := by
  let Q : Polynomial ℝ := P.comp (Polynomial.C (1 / c) * Polynomial.X)
  have hQ : Filter.Tendsto (fun y : ℝ => Q.eval y / Real.exp y) Filter.atTop (nhds 0) :=
    Polynomial.tendsto_div_exp_atTop Q
  have hScale : Filter.Tendsto (fun x : ℝ => c * x) Filter.atTop Filter.atTop := by
    refine (Filter.tendsto_const_mul_atTop_of_pos (f := fun x : ℝ => x) (r := c)
      (l := Filter.atTop) hc).2 ?_
    simpa using! (Filter.tendsto_id : Filter.Tendsto (fun x : ℝ => x) Filter.atTop Filter.atTop)
  have hComp : Filter.Tendsto (fun x : ℝ => Q.eval (c * x) / Real.exp (c * x))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp] using! hQ.comp hScale
  have hEqFun :
      (fun x : ℝ => Q.eval (c * x) / Real.exp (c * x))
        = (fun x : ℝ => P.eval x / Real.exp (c * x)) := by
    funext x
    have hx : Q.eval (c * x) = P.eval x := by
      calc
        Q.eval (c * x)
            = P.eval (Polynomial.eval (c * x) (Polynomial.C (1 / c) * Polynomial.X)) := by
                simp [Q, Polynomial.eval_comp]
        _ = P.eval ((1 / c) * (c * x)) := by
              simp [Polynomial.eval_mul]
        _ = P.eval x := by
              congr 1
              field_simp [hc.ne']
    simp [hx]
  simpa [hEqFun] using hComp

/-- For a positive real rate c, the absolute value of a real polynomial is eventually less than exp (c * x). -/
public lemma Polynomial.eventually_abs_lt_exp_mul
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, |P.eval x| < Real.exp (c * x) := by
  have hTendsto :
      Filter.Tendsto (fun x : ℝ => P.eval x / Real.exp (c * x)) Filter.atTop (nhds 0) :=
    Polynomial.tendsto_div_exp_mul_atTop P hc
  have hLeft : (-1 : ℝ) < 0 := by norm_num
  have hRight : (0 : ℝ) < 1 := by norm_num
  have hEventuallyIoo :
      ∀ᶠ x : ℝ in Filter.atTop, (P.eval x / Real.exp (c * x)) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine hTendsto ?_
    exact Ioo_mem_nhds hLeft hRight
  filter_upwards [hEventuallyIoo] with x hx
  have hxAbs : |P.eval x / Real.exp (c * x)| < 1 := by
    exact (abs_lt).2 hx
  have hExpPos : 0 < Real.exp (c * x) := Real.exp_pos (c * x)
  have hDiv : |P.eval x| / Real.exp (c * x) < 1 := by
    simpa [abs_div, abs_of_pos hExpPos] using hxAbs
  have hMul : |P.eval x| < (1 : ℝ) * Real.exp (c * x) := by
    exact (div_lt_iff₀ hExpPos).1 hDiv
  simpa using hMul

/-- For a positive real rate c, exp (c * x) exceeds the absolute value of a real polynomial above a real threshold. -/
public theorem Polynomial.exp_mul_gt_abs_eventually
    (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℝ, ∀ x : ℝ, x > N → Real.exp (c * x) > |P.eval x| := by
  have hEventual :
      ∀ᶠ x : ℝ in Filter.atTop, |P.eval x| < Real.exp (c * x) :=
    Polynomial.eventually_abs_lt_exp_mul P hc
  rcases Filter.eventually_atTop.mp hEventual with ⟨N, hN⟩
  exact ⟨N, fun x hx => hN x (le_of_lt hx)⟩

open Filter

/-- The exponential approximation error of a real polynomial is eventually at least half the exponential. -/
lemma Polynomial.eventually_half_exp_le_abs_exp_sub_eval
    (p : Polynomial ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp x / 2 ≤ |Real.exp x - p.eval x| := by
  have hRatioBound : ∀ᶠ x : ℝ in Filter.atTop, |p.eval x / Real.exp x| ≤ (1 / 2 : ℝ) := by
    have hIcc : Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ∈ nhds (0 : ℝ) := by
      refine Icc_mem_nhds ?_ ?_
      · norm_num
      · norm_num
    have hEventuallyIcc :
        ∀ᶠ x : ℝ in Filter.atTop,
          p.eval x / Real.exp x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
      (Polynomial.tendsto_div_exp_atTop p).eventually hIcc
    refine hEventuallyIcc.mono ?_
    intro x hx
    exact abs_le.mpr ⟨hx.1, hx.2⟩
  refine hRatioBound.mono ?_
  intro x hx
  have hexpPos : 0 < Real.exp x := Real.exp_pos x
  have hmul : |p.eval x / Real.exp x| * Real.exp x ≤ (1 / 2 : ℝ) * Real.exp x :=
    mul_le_mul_of_nonneg_right hx (le_of_lt hexpPos)
  have hAbsEvalLe : |p.eval x| ≤ Real.exp x / 2 := by
    have hAbsEvalMul : |p.eval x / Real.exp x| * Real.exp x = |p.eval x| := by
      calc
        |p.eval x / Real.exp x| * Real.exp x = (|p.eval x| / Real.exp x) * Real.exp x := by
          rw [abs_div, abs_of_pos hexpPos]
        _ = |p.eval x| := by
          field_simp [hexpPos.ne']
    have hAbsEvalLe' : |p.eval x| ≤ (1 / 2 : ℝ) * Real.exp x := by
      simpa [hAbsEvalMul] using hmul
    calc
      |p.eval x| ≤ (1 / 2 : ℝ) * Real.exp x := hAbsEvalLe'
      _ = Real.exp x / 2 := by ring
  have hSub : Real.exp x / 2 ≤ Real.exp x - |p.eval x| := by
    nlinarith [hAbsEvalLe]
  have hSub' : Real.exp x - |p.eval x| ≤ Real.exp x - p.eval x := by
    nlinarith [le_abs_self (p.eval x)]
  have hSub'' : Real.exp x - p.eval x ≤ |Real.exp x - p.eval x| := by
    simpa using (le_abs_self (Real.exp x - p.eval x))
  exact le_trans hSub (le_trans hSub' hSub'')

/-- The exponential approximation error of a real polynomial eventually exceeds every real bound. -/
lemma Polynomial.eventually_lt_abs_exp_sub_eval
    (p : Polynomial ℝ) (M : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, M < |Real.exp x - p.eval x| := by
  have hTendstoHalfExp :
      Filter.Tendsto (fun x : ℝ => Real.exp x / 2) Filter.atTop Filter.atTop := by
    have hTendstoMul :
        Filter.Tendsto (fun x : ℝ => Real.exp x * (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.atTop_mul_const (by norm_num)
    simpa [div_eq_mul_inv, mul_comm] using hTendstoMul
  have hEventuallyHalfExp : ∀ᶠ x : ℝ in Filter.atTop, M < Real.exp x / 2 :=
    hTendstoHalfExp.eventually_gt_atTop M
  filter_upwards [Polynomial.eventually_half_exp_le_abs_exp_sub_eval p, hEventuallyHalfExp] with x hx1 hx2
  exact lt_of_lt_of_le hx2 hx1

/-- The supremum of the exponential approximation error of a real polynomial is infinite. -/
lemma Polynomial.iSup_abs_exp_sub_eval_eq_top
    (p : Polynomial ℝ) :
    (⨆ x : ℝ, ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)) = ⊤ := by
  by_contra hne
  let g : ℝ → WithTop ℝ := fun x => ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)
  have hne' : iSup g ≠ ⊤ := by
    simpa [g] using hne
  rcases (WithTop.ne_top_iff_exists.mp hne') with ⟨M, hM⟩
  have hEventually : ∀ᶠ x : ℝ in Filter.atTop, M + 1 < |Real.exp x - p.eval x| :=
    Polynomial.eventually_lt_abs_exp_sub_eval p (M + 1)
  rcases (Filter.eventually_atTop.mp hEventually) with ⟨x0, hx0⟩
  have hx : M + 1 < |Real.exp x0 - p.eval x0| := hx0 x0 le_rfl
  have hBdd : BddAbove (Set.range g) := by
    refine ⟨⊤, ?_⟩
    intro y hy
    simp
  have hle : g x0 ≤ iSup g := le_ciSup hBdd x0
  have hleM : g x0 ≤ (M : WithTop ℝ) := by
    simpa [hM] using hle
  have hleM' : |Real.exp x0 - p.eval x0| ≤ M := by
    exact WithTop.coe_le_coe.mp (by simpa [g] using hleM)
  linarith

/-- Every polynomial has infinite global error in approximating the real exponential, and no sequence of polynomials converges uniformly to it. -/
theorem Polynomial.failure_uniform_approximation_exp :
    (∀ p : Polynomial ℝ,
      (⨆ x : ℝ, ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)) = ⊤) ∧
    ¬ ∃ p : ℕ → Polynomial ℝ,
        TendstoUniformly (fun n x => (p n).eval x) Real.exp atTop := by
  constructor
  · intro p
    exact Polynomial.iSup_abs_exp_sub_eval_eq_top p
  · intro hExists
    rcases hExists with ⟨p, hpConv⟩
    have hEventually := Metric.tendstoUniformly_iff.mp hpConv 1 (by norm_num)
    rcases Filter.eventually_atTop.mp hEventually with ⟨N, hN'⟩
    have hN : ∀ x : ℝ, |Real.exp x - (p N).eval x| < 1 := by
      intro x
      simpa [Real.dist_eq] using hN' N le_rfl x
    have hTop :
        (⨆ x : ℝ, ((|Real.exp x - (p N).eval x| : ℝ) : WithTop ℝ)) = ⊤ :=
      Polynomial.iSup_abs_exp_sub_eval_eq_top (p N)
    have hLeOne :
        (⨆ x : ℝ, ((|Real.exp x - (p N).eval x| : ℝ) : WithTop ℝ)) ≤ (1 : WithTop ℝ) := by
      let g : ℝ → WithTop ℝ := fun x => ((|Real.exp x - (p N).eval x| : ℝ) : WithTop ℝ)
      refine ciSup_le ?_
      intro x
      have hx : |Real.exp x - (p N).eval x| < 1 := hN x
      have hx' : g x < (1 : WithTop ℝ) := by
        change ((|Real.exp x - (p N).eval x| : ℝ) : WithTop ℝ) < (1 : WithTop ℝ)
        exact_mod_cast hx
      exact le_of_lt (by simpa [g] using hx')
    have hTopLeOne : (⊤ : WithTop ℝ) ≤ (1 : WithTop ℝ) := by
      simp [hTop] at hLeOne
    exact (not_le_of_gt (show (1 : WithTop ℝ) < ⊤ by simp)) hTopLeOne
