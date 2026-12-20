/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.FieldSimp

/-!
# A smooth exponential cutoff

The function `exp (-1 / x)` for positive `x`, extended by zero on the
nonpositive half-line, agrees with `expNegInvGlue`. It is infinitely
differentiable, and every iterated derivative vanishes at zero. Its Taylor
series at zero is identically zero, while the cutoff is positive immediately
to the right, so it fails to be analytic at zero.

## References

* Terence Tao, *Analysis II*, Section 4.5.
-/

public section

open scoped Topology

/-- The positive-half-line formula exp (-1 / x), extended by zero, equals expNegInvGlue. -/
public lemma expNegInvGlue.eq_cutoff :
    (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) = expNegInvGlue := by
  funext x
  by_cases hx : 0 < x
  · have hxle : ¬ x ≤ 0 := not_le.mpr hx
    have hnegdiv : (-1 / x : ℝ) = -x⁻¹ := by
      have hx0 : x ≠ 0 := ne_of_gt hx
      field_simp [one_div, hx0]
    simp [expNegInvGlue, hx, hxle, hnegdiv]
  · have hx' : x ≤ 0 := le_of_not_gt hx
    simp [expNegInvGlue, hx, hx']

/-- Every iterated derivative of the exponential cutoff vanishes on the negative half-line. -/
public lemma Real.iteratedDeriv_exp_cutoff_zero_on_Iio :
    ∀ k : ℕ,
      Set.EqOn
        (iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0))
        (fun _ => (0 : ℝ))
        (Set.Iio (0 : ℝ)) := by
  intro k
  have hEqOn :
      Set.EqOn
        (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0)
        (fun _ => (0 : ℝ))
        (Set.Iio (0 : ℝ)) := by
    intro x hx
    have hxle : x ≤ 0 := le_of_lt hx
    rw [expNegInvGlue.eq_cutoff]
    exact expNegInvGlue.zero_of_nonpos hxle
  have hEqOnIter :
      Set.EqOn
        (iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0))
        (iteratedDeriv k (fun _ : ℝ => (0 : ℝ)))
        (Set.Iio (0 : ℝ)) :=
    Set.EqOn.iteratedDeriv_of_isOpen hEqOn isOpen_Iio k
  intro x hx
  have hxEq :
      iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) x
        = iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x :=
    hEqOnIter hx
  have hconst : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = (if k = 0 then (0 : ℝ) else 0) := by
    simpa using (iteratedDeriv_const (n := k) (c := (0 : ℝ)) (x := x))
  by_cases hk : k = 0
  · subst hk
    simpa [hxEq] using hconst
  · simp [hk] at hconst
    simpa [hxEq, hconst]

/-- If the exponential cutoff is infinitely differentiable, each of its iterated derivatives vanishes at zero. -/
public lemma Real.iteratedDeriv_exp_cutoff_zero_at_zero
    (hcont : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0)) :
    ∀ k : ℕ,
      iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0) 0 = 0 := by
  intro k
  have hEqOnLeft :
      Set.EqOn
        (iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0))
        (fun _ => (0 : ℝ))
        (Set.Iio (0 : ℝ)) :=
    Real.iteratedDeriv_exp_cutoff_zero_on_Iio k
  have hContIter :
      Continuous (iteratedDeriv k (fun x : ℝ => if 0 < x then Real.exp (-1 / x) else 0)) :=
    by
      have hk' : (k : ℕ∞) ≤ (⊤ : ℕ∞) := le_top
      have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast hk'
      exact hcont.continuous_iteratedDeriv k hk
  have hEqOnClosure := hEqOnLeft.closure hContIter continuous_const
  exact hEqOnClosure (by simp only [closure_Iio, Set.mem_Iic, le_refl])

/-- The exponential cutoff is infinitely differentiable, has every derivative zero at zero, and is not analytic there. -/
public theorem Real.exp_cutoff_smooth_flat_not_analytic :
    let f : ℝ → ℝ := fun x => if 0 < x then Real.exp (-1 / x) else 0
    ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ k : ℕ, iteratedDeriv k f 0 = 0) ∧ ¬ AnalyticAt ℝ f 0 := by
  let f : ℝ → ℝ := fun x => if 0 < x then Real.exp (-1 / x) else 0
  have hf : f = expNegInvGlue := by
    simpa [f] using expNegInvGlue.eq_cutoff
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [hf]
    exact expNegInvGlue.contDiff
  have hDerivsZero : ∀ k : ℕ, iteratedDeriv k f 0 = 0 := by
    simpa [f] using Real.iteratedDeriv_exp_cutoff_zero_at_zero hSmooth
  have hNotAnalytic : ¬ AnalyticAt ℝ f 0 := by
    rw [hf]
    exact expNegInvGlue.not_analyticAt_zero
  exact ⟨hSmooth, hDerivsZero, hNotAnalytic⟩
