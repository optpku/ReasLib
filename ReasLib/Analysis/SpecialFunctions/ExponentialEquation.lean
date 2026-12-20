/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Tactic.Linarith

/-!
# The exponential differential equation

For a positive differentiable solution of `f′ = f`, the derivative of
`log ∘ f` is one, so `log (f x) - x` is constant. In particular,
a positive real-analytic solution is a positive constant times `Real.exp`.

`ExpAxioms` packages the normalization at zero, the derivative equation,
monotonicity, range and limits, and the addition and rational scaling
laws. The real exponential is the unique function satisfying these laws
and the unique global solution of `f′ = f` with `f 0 = 1`.

## References

* Terence Tao, *Analysis II*, Chapter 4, Section 4.5.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 5, Section 5.4.
-/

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

@[expose] public section

open Set Filter

/-- A real function satisfies the normalized exponential laws: its derivative equals
itself, it is strictly increasing and takes every positive value, has the exponential
endpoint limits, and respects addition and rational scaling. -/
def ExpAxioms (E : ℝ → ℝ) : Prop :=
  E 0 = 1 ∧
    (∀ x, HasDerivAt E (E x) x) ∧
    StrictMono E ∧
    (∀ y, 0 < y → ∃ x, E x = y) ∧
    Tendsto E atBot (nhds 0) ∧
    Tendsto E atTop atTop ∧
    (∀ x y, E (x + y) = E x * E y) ∧
    (∀ (q : ℚ) (x : ℝ), E (q * x) = Real.rpow (E x) q)

/-- `Real.exp` satisfies the axioms characterizing the exponential. -/
lemma exp_satisfies_ExpAxioms : ExpAxioms Real.exp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro x
    simpa using Real.hasDerivAt_exp x
  · simpa using Real.exp_strictMono
  · intro y hy
    refine ⟨Real.log y, ?_⟩
    simpa using Real.exp_log hy
  · simpa using Real.tendsto_exp_atBot
  · simpa using Real.tendsto_exp_atTop
  · intro x y
    simpa using Real.exp_add x y
  · intro q x
    simpa [mul_comm] using (Real.exp_mul x (q : ℝ))

/-- There exists a unique real function satisfying the normalized exponential laws. -/
theorem exists_unique_exp_function : ∃! E : ℝ → ℝ, ExpAxioms E := by
  refine ⟨Real.exp, exp_satisfies_ExpAxioms, ?_⟩
  intro E hE
  ext x
  rcases hE with ⟨hE0, hderiv, -, -, -, -, hmul, -⟩
  have hne : ∀ z, E z ≠ 0 := by
    intro z hz
    have : (1 : ℝ) = 0 := by
      calc
        (1 : ℝ) = E 0 := by simp [hE0]
        _ = E (z + -z) := by simp
        _ = E z * E (-z) := by simpa using hmul z (-z)
        _ = 0 := by simp [hz]
    exact one_ne_zero this
  have hpos : ∀ z, 0 < E z := by
    intro z
    have hne' : E (z / 2) ≠ 0 := hne (z / 2)
    have hmul' : E z = E (z / 2) * E (z / 2) := by
      simpa [add_halves] using hmul (z / 2) (z / 2)
    have hpos' : 0 < E (z / 2) * E (z / 2) := mul_self_pos.2 hne'
    simpa [hmul'] using hpos'
  have hderiv_log : ∀ z, HasDerivAt (fun t => Real.log (E t)) 1 z := by
    intro z
    have hne' : E z ≠ 0 := hne z
    have hlog' : HasDerivAt Real.log (1 / E z) (E z) := by
      simpa [one_div] using (Real.hasDerivAt_log hne')
    simpa [one_div, hne'] using! hlog'.comp z (hderiv z)
  have hInt : ∫ t in (0 : ℝ)..x, (1 : ℝ) = Real.log (E x) - Real.log (E 0) := by
    have hderiv' : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun s => Real.log (E s)) 1 t := by
      intro t ht
      exact hderiv_log t
    have hint :
        IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (0 : ℝ) x := by
      simp
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
        (f := fun s => Real.log (E s)) (f' := fun _ => (1 : ℝ)) hderiv' hint)
  have hlogE : Real.log (E x) = x := by
    have hx : x = Real.log (E x) - Real.log (E 0) := by
      calc
        x = ∫ t in (0 : ℝ)..x, (1 : ℝ) := by simp
        _ = Real.log (E x) - Real.log (E 0) := hInt
    have hx' : x + Real.log (E 0) = Real.log (E x) := (eq_sub_iff_add_eq).1 hx
    have hlogE0 : Real.log (E 0) = 0 := by simp [hE0]
    simpa [hlogE0] using hx'.symm
  have hxpos : 0 < E x := hpos x
  calc
    E x = Real.exp (Real.log (E x)) := by simpa using (Real.exp_log hxpos).symm
    _ = Real.exp x := by simp [hlogE]

/-- The real exponential is the unique global solution of the ordinary differential equation
`f′ = f` with initial value `f 0 = 1`. -/
theorem Real.existsUnique_hasDerivAt_eq_self_zero_eq_one :
    ∃! f : ℝ → ℝ, (∀ x : ℝ, HasDerivAt f (f x) x) ∧ f 0 = 1 := by
  refine ⟨Real.exp, ⟨Real.hasDerivAt_exp, Real.exp_zero⟩, ?_⟩
  intro g hg
  exact ODE_solution_unique_univ (v := fun _ y : ℝ => y)
    (s := fun _ => Set.univ) (K := 1) (t₀ := 0)
    (fun _ => (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).lipschitzOnWith)
    (fun t => ⟨hg.1 t, Set.mem_univ _⟩)
    (fun t => ⟨Real.hasDerivAt_exp t, Set.mem_univ _⟩)
    (hg.2.trans Real.exp_zero.symm)
