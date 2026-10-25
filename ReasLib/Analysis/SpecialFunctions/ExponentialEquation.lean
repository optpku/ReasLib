/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Tactic.Linarith

public section

open scoped Topology

/-- The logarithmic derivative of a positive differentiable solution of f′ = f equals one. -/
public lemma Real.deriv_log_eq_one_of_deriv_eq_self
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∀ x : ℝ, deriv (fun y : ℝ => Real.log (f y)) x = 1 := by
  intro x
  have hf_ne : f x ≠ 0 := ne_of_gt (hf_pos x)
  have hHasDeriv : HasDerivAt f (deriv f x) x := (hf_diff x).hasDerivAt
  have hHasDerivLog :
      HasDerivAt (fun y : ℝ => Real.log (f y)) (deriv f x / f x) x :=
    hHasDeriv.log hf_ne
  calc
    deriv (fun y : ℝ => Real.log (f y)) x = deriv f x / f x := hHasDerivLog.deriv
    _ = f x / f x := by rw [hf_deriv x]
    _ = 1 := by simp [hf_ne]

/-- For a positive differentiable solution of f′ = f, log (f x) minus x equals log (f 0). -/
public lemma Real.log_sub_id_eq_log_zero_of_deriv_eq_self
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0) := by
  have hDerivLog :
      ∀ x : ℝ, deriv (fun y : ℝ => Real.log (f y)) x = 1 :=
    Real.deriv_log_eq_one_of_deriv_eq_self hf_pos hf_diff hf_deriv
  have hDiffLog : Differentiable ℝ (fun y : ℝ => Real.log (f y)) := by
    intro x
    have hf_ne : f x ≠ 0 := ne_of_gt (hf_pos x)
    exact ((hf_diff x).hasDerivAt.log hf_ne).differentiableAt
  have hDiffSub : Differentiable ℝ (fun y : ℝ => Real.log (f y) - y) :=
    hDiffLog.sub differentiable_id
  have hDerivSubZero : ∀ x : ℝ, deriv (fun y : ℝ => Real.log (f y) - y) x = 0 := by
    intro x
    have hf_ne : f x ≠ 0 := ne_of_gt (hf_pos x)
    have hDiffLogAt : DifferentiableAt ℝ (fun y : ℝ => Real.log (f y)) x :=
      ((hf_diff x).hasDerivAt.log hf_ne).differentiableAt
    have hDerivId : deriv (fun y : ℝ => y) x = 1 := by
      simpa using (deriv_id (x := x) (𝕜 := ℝ))
    calc
      deriv (fun y : ℝ => Real.log (f y) - y) x
          = deriv (fun y : ℝ => Real.log (f y)) x - deriv (fun y : ℝ => y) x :=
            deriv_sub hDiffLogAt differentiableAt_id
      _ = 1 - 1 := by rw [hDerivLog x, hDerivId]
      _ = 0 := by ring
  intro x
  have hConst :
      (fun y : ℝ => Real.log (f y) - y) x = (fun y : ℝ => Real.log (f y) - y) 0 :=
    is_const_of_deriv_eq_zero hDiffSub hDerivSubZero x 0
  simpa using hConst

/-- A positive function satisfying log (f x) minus x equals log (f 0) has the form f 0 times exp x. -/
public lemma Real.eq_mul_exp_of_log_sub_id_eq
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hlog_const : ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0)) :
    ∀ x : ℝ, f x = f 0 * Real.exp x := by
  intro x
  have hLogEq : Real.log (f x) = x + Real.log (f 0) := by
    linarith [hlog_const x]
  calc
    f x = Real.exp (Real.log (f x)) := by rw [Real.exp_log (hf_pos x)]
    _ = Real.exp (x + Real.log (f 0)) := by rw [hLogEq]
    _ = Real.exp x * Real.exp (Real.log (f 0)) := by rw [Real.exp_add]
    _ = Real.exp x * f 0 := by rw [Real.exp_log (hf_pos 0)]
    _ = f 0 * Real.exp x := by ring

/-- A positive real analytic solution of f′ = f on the real line is a positive constant times the exponential. -/
public theorem Real.analytic_deriv_eq_self_exists_pos_const_mul_exp
    {f : ℝ → ℝ}
    (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_analytic : AnalyticOn ℝ f Set.univ)
    (hf_deriv : ∀ x : ℝ, deriv f x = f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, f x = C * Real.exp x := by
  have hf_diff : Differentiable ℝ f :=
    by
      simpa [differentiableOn_univ] using hf_analytic.differentiableOn
  have hLogConst : ∀ x : ℝ, Real.log (f x) - x = Real.log (f 0) :=
    Real.log_sub_id_eq_log_zero_of_deriv_eq_self hf_pos hf_diff hf_deriv
  have hExpForm : ∀ x : ℝ, f x = f 0 * Real.exp x :=
    Real.eq_mul_exp_of_log_sub_id_eq hf_pos hLogConst
  refine ⟨f 0, hf_pos 0, ?_⟩
  intro x
  exact hExpForm x
