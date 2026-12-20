/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar auxiliary functions for self-concordance

The functions `ω(t) = t - log (1 + t)` on `(-1, ∞)` and
`ω_*(τ) = -τ - log (1 - τ)` on `(-∞, 1)` are convex. The module gives
their derivative formulas and the Fenchel equality at `τ = ω'(t)`.
It also proves rational upper and lower estimates on the nonnegative
parts of their domains and a quadratic-minus-cubic lower estimate for
`ω`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

@[expose] public section

noncomputable section

/-- The self-concordant auxiliary function `ω(t) = t - log (1 + t)` on `(-1, ∞)`. -/
def selfConcordantOmega : Set.Ioi (-1 : ℝ) → ℝ :=
  fun t ↦ t - Real.log (1 + t)

/-- The companion self-concordant auxiliary function `ω_*(τ) = -τ - log (1 - τ)` on `(-∞, 1)`. -/
def selfConcordantOmegaStar : Set.Iio (1 : ℝ) → ℝ :=
  fun τ ↦ -τ - Real.log (1 - τ)

/-- The derivative branch `ω'(t) = t / (1 + t)` of `ω`, defined on its natural domain
`(-1, ∞)`. -/
def selfConcordantOmegaDeriv : Set.Ioi (-1 : ℝ) → ℝ :=
  fun t ↦ t / (1 + t)

/-- The inverse branch `ω'_*(τ) = τ / (1 - τ)` of the derivative branch `ω'`, defined on
`(-∞, 1)`. -/
def selfConcordantOmegaPrimeStar : Set.Iio (1 : ℝ) → ℝ :=
  fun τ ↦ τ / (1 - τ)

namespace SelfConcordantAuxiliaryFunction

scoped notation:max "ω" => selfConcordantOmega
scoped notation:max "ω_*" => selfConcordantOmegaStar
scoped notation:max "ω'" => selfConcordantOmegaDeriv
scoped notation:max "ω'_*" => selfConcordantOmegaPrimeStar

end SelfConcordantAuxiliaryFunction

open scoped SelfConcordantAuxiliaryFunction

/-- If `r < 1 / M_f`, then the scaled quantity `M_f r` lies in the natural domain of `ω_*`. -/
theorem mf_mul_lt_one_of_lt_inv {Mf : NNReal} {r : ℝ} (hr : r < 1 / (Mf : ℝ)) :
    (Mf : ℝ) * r < 1 := by
  by_cases hMf : Mf = 0
  · simp [hMf]
  · have hMf_pos : 0 < Mf := lt_of_le_of_ne Mf.2 (Ne.symm hMf)
    have hMf' : 0 < (Mf : ℝ) := by
      exact_mod_cast hMf_pos
    have hlt :
        (Mf : ℝ) * r < (Mf : ℝ) * (1 / (Mf : ℝ)) := by
      exact mul_lt_mul_of_pos_left hr hMf'
    have hunit : (Mf : ℝ) * (1 / (Mf : ℝ)) = 1 := by
      field_simp [ne_of_gt hMf']
    calc
      (Mf : ℝ) * r < (Mf : ℝ) * (1 / (Mf : ℝ)) := hlt
      _ = 1 := hunit

/-- If `r ≥ 0`, then the scaled quantity `M_f r` lies in the natural domain of `ω`. -/
theorem neg_one_lt_mf_mul_of_nonneg {Mf : NNReal} {r : ℝ} (hr : 0 ≤ r) :
    -1 < (Mf : ℝ) * r := by
  have hMf : 0 ≤ (Mf : ℝ) := by
    exact_mod_cast Mf.2
  nlinarith

/-- The canonical `ω` argument attached to a scalar `r` whose scaled value lies in the natural
domain of `ω`. -/
def selfConcordantOmegaArg (Mf : NNReal) (r : ℝ) (hr : -1 < (Mf : ℝ) * r) : Set.Ioi (-1 : ℝ) :=
  ⟨(Mf : ℝ) * r, hr⟩

/-- Coercing `selfConcordantOmegaArg Mf r hr` back to `ℝ` recovers `M_f r`. -/
@[simp] theorem coe_selfConcordantOmegaArg
    (Mf : NNReal) (r : ℝ) (hr : -1 < (Mf : ℝ) * r) :
    ↑(selfConcordantOmegaArg Mf r hr) = (Mf : ℝ) * r :=
  rfl

/-- The point `1 / 2` in the natural domain `(-1, ∞)` of `ω`. -/
def selfConcordantOmegaOneHalfArg : Set.Ioi (-1 : ℝ) :=
  ⟨1 / 2, by norm_num⟩

/-- Coercing `selfConcordantOmegaOneHalfArg` back to `ℝ` recovers `1 / 2`. -/
@[simp] theorem coe_selfConcordantOmegaOneHalfArg :
    ↑selfConcordantOmegaOneHalfArg = (1 / 2 : ℝ) :=
  rfl

/-- The value `ω(1 / 2)`. -/
def selfConcordantOmegaAtOneHalf : ℝ :=
  ω selfConcordantOmegaOneHalfArg

/-- The canonical `ω_*` argument attached to a scalar `r` satisfying `(Mf : ℝ) * r < 1`. -/
def selfConcordantOmegaStarArg (Mf : NNReal) (r : ℝ) (hr : (Mf : ℝ) * r < 1) :
    Set.Iio (1 : ℝ) :=
  ⟨(Mf : ℝ) * r, hr⟩

/-- Coercing `selfConcordantOmegaStarArg Mf r hr` back to `ℝ` recovers `M_f r`. -/
@[simp] theorem coe_selfConcordantOmegaStarArg
    (Mf : NNReal) (r : ℝ) (hr : (Mf : ℝ) * r < 1) :
    ↑(selfConcordantOmegaStarArg Mf r hr) = (Mf : ℝ) * r :=
  rfl

/-- Evaluating `ω` at a point of `(-1, ∞)` recovers the explicit formula
`t - log (1 + t)`. -/
@[simp] theorem selfConcordantOmega_apply (t : Set.Ioi (-1 : ℝ)) :
    ω t = t - Real.log (1 + t) :=
  rfl

/-- Evaluating `ω_*` at a point of `(-∞, 1)` recovers the formula
 `-τ - log (1 - τ)`. -/
@[simp] theorem selfConcordantOmegaStar_apply (τ : Set.Iio (1 : ℝ)) :
    ω_* τ = -τ - Real.log (1 - τ) :=
  rfl

/-- Evaluating `ω'` at a point of `(-1, ∞)` recovers the explicit derivative formula
`t / (1 + t)`. -/
@[simp] theorem selfConcordantOmegaDeriv_apply (t : Set.Ioi (-1 : ℝ)) :
    ω' t = t / (1 + t) :=
  rfl

/-- Evaluating `ω'_*` at a point of `(-∞, 1)` recovers the explicit inverse-branch formula
`τ / (1 - τ)`. -/
@[simp] theorem selfConcordantOmegaPrimeStar_apply (τ : Set.Iio (1 : ℝ)) :
    ω'_* τ = τ / (1 - τ) :=
  rfl

/-- The Fenchel equality for the self-concordant auxiliary function at its derivative. -/
theorem selfConcordantOmega_eq_fenchelSupport_of_slope
    (t : Set.Ioi (-1 : ℝ)) (τ : Set.Iio (1 : ℝ)) (hτ : (τ : ℝ) = ω' t) :
    ω t = (t : ℝ) * ω' t - ω_* τ := by
  have ht : -1 < (t : ℝ) := t.2
  have hden : 0 < 1 + (t : ℝ) := by linarith
  have hratio : 1 - (t : ℝ) / (1 + (t : ℝ)) = (1 + (t : ℝ))⁻¹ := by
    field_simp [ne_of_gt hden] <;> ring
  rw [selfConcordantOmega_apply, selfConcordantOmegaStar_apply, hτ,
    selfConcordantOmegaDeriv_apply, hratio, Real.log_inv]
  field_simp [ne_of_gt hden] <;> ring

-- Proof sketch: use the elementary denominator comparison
-- `1 + (2 / 3) t ≤ 1 + t` for `t ≥ 0`, then divide the common numerator `t^2` by the
-- corresponding positive denominators.
/-- The simpler lower rational approximation with denominator `1 + t` is bounded above by the
intermediate lower bound with denominator `1 + (2 / 3) t`. -/
theorem selfConcordantOmega_simpleLower_le_refined
    {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + t)) ≤
      t ^ 2 / (2 * (1 + (2 / 3 : ℝ) * t)) := by
  -- Compare the positive denominators and clear them in one pass.
  have hden₁ : 0 < 2 * (1 + t) := by nlinarith
  have hden₂ : 0 < 2 * (1 + (2 / 3 : ℝ) * t) := by nlinarith
  field_simp [hden₁.ne', hden₂.ne']
  nlinarith

/-- The scalar lower bound
`t ^ 2 / (2 * (1 + (2 / 3) t)) ≤ t - log (1 + t)` on `[0, ∞)`. -/
lemma omegaIntermediateLowerBoundRaw
    {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + (2 / 3 : ℝ) * t)) ≤ t - Real.log (1 + t) := by
  let g : ℝ → ℝ := fun x ↦ x - Real.log (1 + x) - x ^ 2 / (2 * (1 + (2 / 3 : ℝ) * x))
  -- Show that the gap is monotone on `[0, ∞)`.
  have hderiv :
      ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt g (x ^ 3 / ((x + 1) * (2 * x + 3) ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hx1 : 1 + x ≠ 0 := by nlinarith
    have hx2 : 2 * x + 3 ≠ 0 := by nlinarith
    have hlog :
        HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹) x := by
      simpa using (((hasDerivAt_id x).const_add 1).log hx1)
    have hmain :
        HasDerivAt (fun y : ℝ ↦ y - Real.log (1 + y)) (x / (1 + x)) x := by
      have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
        field_simp [hx1]
        ring
      rw [← heq]
      exact (hasDerivAt_id x).sub hlog
    have hfrac :
        HasDerivAt
          (fun y : ℝ ↦ y ^ 2 / (2 * y + 3))
          ((2 * x * (2 * x + 3) - x ^ 2 * 2) / (2 * x + 3) ^ 2) x := by
      have hden : HasDerivAt (fun y : ℝ ↦ 2 * y + 3) 2 x := by
        simpa
            [two_mul, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
          (((hasDerivAt_id x).const_mul 2).const_add 3)
      simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using
        (hasDerivAt_pow 2 x).fun_div hden hx2
    have hquad :
        HasDerivAt
          (fun y : ℝ ↦ y ^ 2 / (2 * (1 + (2 / 3 : ℝ) * y)))
          (3 * x * (x + 3) / (2 * x + 3) ^ 2) x := by
      have hfun : (fun y : ℝ ↦ y ^ 2 / (2 * (1 + (2 / 3 : ℝ) * y))) =
          (fun y : ℝ ↦ (3 / 2 : ℝ) * (y ^ 2 / (2 * y + 3))) := by
        funext y
        have hden : 2 * (1 + (2 / 3 : ℝ) * y) = (2 / 3) * (2 * y + 3) := by ring
        rw [hden]
        by_cases hy : 2 * y + 3 = 0
        · simp [hy]
        · field_simp [hy]
      have heq : (3 / 2 : ℝ) * ((2 * x * (2 * x + 3) - x ^ 2 * 2) / (2 * x + 3) ^ 2) =
          3 * x * (x + 3) / (2 * x + 3) ^ 2 := by
        field_simp [hx2]
        ring
      rw [hfun, ← heq]
      exact hfrac.const_mul (3 / 2 : ℝ)
    have hderivEq :
        x / (1 + x) - 3 * x * (x + 3) / (2 * x + 3) ^ 2 =
          x ^ 3 / ((x + 1) * (2 * x + 3) ^ 2) := by
      field_simp [hx1, hx2]
      ring
    rw [← hderivEq]
    exact hmain.sub hquad
  have hcont : ContinuousOn g (Set.Ici 0) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun x ↦
      x ^ 3 / ((x + 1) * (2 * x + 3) ^ 2)) hcont ?_ ?_
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      exact (hderiv x (Set.mem_Ici.mpr hx'.le)).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa [interior_Ici] using hx
      have hx1 : 0 < x + 1 := by nlinarith
      have hx2 : 0 < (2 * x + 3) ^ 2 := by positivity
      positivity
  -- Evaluate the monotone gap at `0` and transport the conclusion back to `t`.
  have hgap : 0 ≤ g t := by
    have hmono' : g 0 ≤ g t := hmono (by simp) ht ht
    have hzero : g 0 = 0 := by simp [g]
    simpa only [hzero] using hmono'
  exact sub_nonneg.mp hgap

/-- On the nonnegative half-line, `ω(t)` dominates the cubic polynomial `t²/2 - t³/3`. -/
theorem selfConcordantOmega_quadratic_sub_cubic_le
    (t : Set.Ioi (-1 : ℝ)) (ht : 0 ≤ (t : ℝ)) :
    (t : ℝ) ^ 2 / 2 - (t : ℝ) ^ 3 / 3 ≤ ω t := by
  refine le_trans ?_ (omegaIntermediateLowerBoundRaw ht)
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [sq_nonneg ((t : ℝ) ^ 2)]

/-- The scalar upper bound
`t - log (1 + t) ≤ t ^ 2 / (2 + t)` on `[0, ∞)`. -/
lemma selfConcordantOmega_upperBound_formula
    {t : ℝ} (ht : 0 ≤ t) :
    t - Real.log (1 + t) ≤ t ^ 2 / (2 + t) := by
  -- Use mathlib's sharp lower bound on `log (1 + t)` and rearrange.
  have hlog : 2 * t / (t + 2) ≤ Real.log (1 + t) :=
    Real.le_log_one_add_of_nonneg ht
  have ht2 : 0 < t + 2 := by linarith
  have hrewrite : 2 * t / (t + 2) = t - t ^ 2 / (t + 2) := by
    field_simp [ht2.ne']
    ring
  have hcalc : t - t ^ 2 / (t + 2) ≤ Real.log (1 + t) := by
    simpa [hrewrite] using hlog
  have hsub : t - Real.log (1 + t) ≤ t ^ 2 / (t + 2) := by
    linarith
  simpa [add_comm] using hsub

/-- The scalar lower bound
`τ ^ 2 / (2 - τ) ≤ -τ - log (1 - τ)` on `[0, 1)`. -/
lemma selfConcordantOmegaStar_lowerBound_formula
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    τ ^ 2 / (2 - τ) ≤ -τ - Real.log (1 - τ) := by
  let x : ℝ := τ / (2 - τ)
  have h1τ : 0 < 1 - τ := by linarith
  have h2τ : 0 < 2 - τ := by linarith
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hx1 : x < 1 := by
    dsimp [x]
    refine (div_lt_one h2τ).2 ?_
    linarith
  have hx_add : 1 + x = 2 / (2 - τ) := by
    dsimp [x]
    field_simp [h2τ.ne']
    ring
  have hx_sub : 1 - x = 2 * (1 - τ) / (2 - τ) := by
    dsimp [x]
    field_simp [h2τ.ne']
    ring
  have hratio : (1 + x) / (1 - x) = (1 - τ)⁻¹ := by
    rw [hx_add, hx_sub]
    field_simp [h1τ.ne', h2τ.ne']
  have hseries : x ≤ -(2⁻¹ * Real.log (1 - τ)) := by
    simpa [x, hratio, Real.log_inv] using Real.sum_range_le_log_div hx0 hx1 1
  have hlog : 2 * τ / (2 - τ) ≤ -Real.log (1 - τ) := by
    have hdouble : 2 * x ≤ -Real.log (1 - τ) := by
      nlinarith [hseries]
    calc
      2 * τ / (2 - τ) = 2 * x := by
        dsimp [x]
        field_simp [h2τ.ne']
      _ ≤ -Real.log (1 - τ) := hdouble
  have hrewrite : 2 * τ / (2 - τ) - τ = τ ^ 2 / (2 - τ) := by
    field_simp [h2τ.ne']
    ring
  linarith [hlog, hrewrite]

/-- The scalar upper bound
`-τ - log (1 - τ) ≤ τ ^ 2 / (2 * (1 - τ))` on `[0, 1)`. -/
lemma omegaStarUpperBoundRaw
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    -τ - Real.log (1 - τ) ≤ τ ^ 2 / (2 * (1 - τ)) := by
  let x : ℝ := τ / (2 - τ)
  have h1τ : 0 < 1 - τ := by linarith
  have h2τ : 0 < 2 - τ := by linarith
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hx1 : x < 1 := by
    dsimp [x]
    refine (div_lt_one h2τ).2 ?_
    linarith
  have hx_add : 1 + x = 2 / (2 - τ) := by
    dsimp [x]
    field_simp [h2τ.ne']
    ring
  have hx_sub : 1 - x = 2 * (1 - τ) / (2 - τ) := by
    dsimp [x]
    field_simp [h2τ.ne']
    ring
  have hratio : (1 + x) / (1 - x) = (1 - τ)⁻¹ := by
    rw [hx_add, hx_sub]
    field_simp [h1τ.ne', h2τ.ne']
  have htail : 2 * (x + x ^ 3 / (1 - x ^ 2)) = τ * (2 - τ) / (2 * (1 - τ)) := by
    have hx_cube : x ^ 3 / (1 - x ^ 2) = τ ^ 3 / (4 * (1 - τ) * (2 - τ)) := by
      calc
        x ^ 3 / (1 - x ^ 2) = (τ ^ 3 / (2 - τ) ^ 3) / ((4 - 4 * τ) / (2 - τ) ^ 2) := by
          dsimp [x]
          field_simp [h1τ.ne', h2τ.ne']
          have hden : (2 - τ) ^ 2 - τ ^ 2 = 4 * (1 - τ) := by ring
          rw [hden]
          field_simp [h1τ.ne']
        _ = τ ^ 3 / (4 * (1 - τ) * (2 - τ)) := by
          have h4eq : 4 - 4 * τ = 4 * (1 - τ) := by ring
          rw [h4eq]
          field_simp [h1τ.ne', h2τ.ne']
    rw [hx_cube]
    dsimp [x]
    have h4 : 4 - τ * 4 ≠ 0 := by nlinarith
    field_simp [h1τ.ne', h2τ.ne', h4]
    have haux : τ ^ 3 * (4 - τ * 4)⁻¹ * 4 - τ ^ 4 * (4 - τ * 4)⁻¹ * 4 = τ ^ 3 := by
      have h4eq : 4 - τ * 4 = 4 * (1 - τ) := by ring
      rw [h4eq]
      field_simp [h1τ.ne']
    linarith
  have hseries :
      -(2⁻¹ * Real.log (1 - τ)) ≤ x + x ^ 3 / (1 - x ^ 2) := by
    simpa [x, hratio, Real.log_inv] using Real.log_div_le_sum_range_add hx0 hx1 1
  have hlog : -Real.log (1 - τ) ≤ τ * (2 - τ) / (2 * (1 - τ)) := by
    have hdouble : -Real.log (1 - τ) ≤ 2 * (x + x ^ 3 / (1 - x ^ 2)) := by
      nlinarith [hseries]
    calc
      -Real.log (1 - τ) ≤ 2 * (x + x ^ 3 / (1 - x ^ 2)) := hdouble
      _ = τ * (2 - τ) / (2 * (1 - τ)) := htail
  have hrewrite : τ * (2 - τ) / (2 * (1 - τ)) - τ = τ ^ 2 / (2 * (1 - τ)) := by
    field_simp [h1τ.ne']
    ring
  linarith [hlog, hrewrite]

-- Proof sketch: compare `ω' (t) = t / (1 + t)` with the derivatives of
-- `t ↦ t^2 / (2 * (1 + (2 / 3) * t))` and `t ↦ t^2 / (2 + t)` on `[0, ∞)`, use that all three
-- functions vanish at `t = 0`, and integrate the derivative inequalities.
/-- For `t ≥ 0`, the self-concordant auxiliary function
`ω(t)` lies between the rational bounds
`t² / (2 * (1 + (2 / 3) t))` and `t² / (2 + t)`. -/
theorem selfConcordantOmega_bounds
    {t : ℝ} (ht : 0 ≤ t) :
    let tω := selfConcordantOmegaArg 1 t (by
      have h : -1 < ((1 : NNReal) : ℝ) * t := neg_one_lt_mf_mul_of_nonneg ht
      simpa using h)
    t ^ 2 / (2 * (1 + (2 / 3 : ℝ) * t)) ≤ ω tω ∧
      ω tω ≤ t ^ 2 / (2 + t) := by
  dsimp
  constructor
  · -- Rewrite the owner-level value `ω tω` to the textbook scalar formula and apply the raw bound.
    simpa using omegaIntermediateLowerBoundRaw ht
  · -- The upper bound follows from the same owner-level rewrite.
    simpa using selfConcordantOmega_upperBound_formula ht

-- Proof sketch: compare `ω'_* (t) = t / (1 - t)` with the derivatives of
-- `t ↦ t^2 / (2 - t)` and `t ↦ t^2 / (2 * (1 - t))` on `[0, 1)`, note that all three functions
-- vanish at `t = 0`, and integrate the derivative inequalities along the interval.
/-- For `t ∈ [0, 1)`, the auxiliary function `ω_*(t)` is squeezed between
`t² / (2 - t)` and `t² / (2 * (1 - t))`. -/
theorem selfConcordantOmegaStar_bounds
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    let τω := selfConcordantOmegaStarArg 1 τ (by simpa using hτ1)
    τ ^ 2 / (2 - τ) ≤ ω_* τω ∧
      ω_* τω ≤ τ ^ 2 / (2 * (1 - τ)) := by
  dsimp
  constructor
  · -- Reduce `ω_* τω` to `-τ - log (1 - τ)` and apply the raw lower estimate.
    simpa using selfConcordantOmegaStar_lowerBound_formula hτ0 hτ1
  · -- Reduce `ω_* τω` to `-τ - log (1 - τ)` and apply the raw upper estimate.
    simpa using omegaStarUpperBoundRaw hτ0 hτ1

-- Proof sketch: compute the second derivatives of the two scalar functions,
-- `ω''(t) = (1 + t)⁻²` on `(-1, ∞)` and `ω_*''(τ) = (1 - τ)⁻²` on `(-∞, 1)`,
-- and apply the standard one-variable criterion that nonnegative second derivative
-- on a convex interval implies convexity.

/-- The zero-default extension of `ω` agrees with `x - log (1 + x)` on `(-1, ∞)`. -/
private lemma selfConcordantOmega_extend_eqOn_raw :
    Set.EqOn (Function.extend Subtype.val ω 0)
      (fun x : ℝ ↦ x - Real.log (1 + x))
      (Set.Ioi (-1 : ℝ)) := by
  intro x hx
  -- On the subtype domain, `Function.extend` reduces to ordinary evaluation of `ω`.
  rw [Function.extend_val_apply hx]
  simp

/-- On `(-1, ∞)`, the derivative of `x - log (1 + x)` is `1 - (1 + x)⁻¹`. -/
private lemma selfConcordantOmega_raw_hasDerivAt {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun y : ℝ ↦ y - Real.log (1 + y)) (1 - (1 + x)⁻¹) x := by
  have hx_ne : 1 + x ≠ 0 := by linarith
  -- Differentiate `x` and `log (1 + x)` separately, then simplify the resulting scalar algebra.
  have h_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹) x := by
    simpa only [id_eq, one_div] using ((hasDerivAt_id x).const_add 1).log hx_ne
  exact (hasDerivAt_id x).fun_sub h_log

/-- On `(-1, ∞)`, the derivative of `1 - (1 + x)⁻¹` is `((1 + x)^2)⁻¹`. -/
private lemma selfConcordantOmega_raw_deriv_hasDerivAt {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun y : ℝ ↦ 1 - (1 + y)⁻¹) (((1 + x) ^ 2)⁻¹) x := by
  have hx_ne : 1 + x ≠ 0 := by linarith
  -- Differentiate the inverse directly to obtain the reciprocal-square term.
  have h_inv :
      HasDerivAt (fun y : ℝ ↦ (1 + y)⁻¹) (-1 / (1 + x) ^ 2) x := by
    exact ((hasDerivAt_id x).const_add 1).fun_inv hx_ne
  -- Subtracting the inverse derivative from the constant `1` yields the positive reciprocal term.
  simpa [div_eq_mul_inv] using (hasDerivAt_const x (1 : ℝ)).fun_sub h_inv

/-- The scalar function `x ↦ x - log (1 + x)` is convex on `(-1, ∞)`. -/
private lemma selfConcordantOmega_raw_convexOn :
    ConvexOn ℝ (Set.Ioi (-1 : ℝ))
      (fun x : ℝ ↦ x - Real.log (1 + x)) := by
  -- The open interval is convex, so it suffices to show the second derivative is nonnegative.
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (-1 : ℝ))
    (f' := fun x : ℝ ↦ 1 - (1 + x)⁻¹)
    (f'' := fun x : ℝ ↦ ((1 + x) ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · intro x hx
    -- The first derivative witness gives continuity on the interval for free.
    exact (selfConcordantOmega_raw_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    -- Since `(-1, ∞)` is open, the within-derivative matches the ordinary derivative.
    simpa [interior_Ioi] using
      (selfConcordantOmega_raw_hasDerivAt (by simpa [interior_Ioi] using hx)).hasDerivWithinAt
  · intro x hx
    -- Apply the same open-set reduction to the derivative formula itself.
    simpa [interior_Ioi] using
      (selfConcordantOmega_raw_deriv_hasDerivAt (by simpa [interior_Ioi] using hx)).hasDerivWithinAt
  · intro x hx
    have hx_pos : 0 < 1 + x := by
      have : -1 < x := by simpa [interior_Ioi] using hx
      linarith
    -- The second derivative is the reciprocal of a positive square.
    have hx_sq_pos : 0 < (1 + x) ^ 2 := by positivity
    have hx_inv_pos : 0 < (((1 + x) ^ 2)⁻¹ : ℝ) := by positivity
    exact le_of_lt hx_inv_pos

/-- The zero-default extension of `ω_*` agrees with `-x - log (1 - x)` on `(-∞, 1)`. -/
private lemma selfConcordantOmegaStar_extend_eqOn_raw :
    Set.EqOn (Function.extend Subtype.val ω_* 0)
      (fun x : ℝ ↦ -x - Real.log (1 - x))
      (Set.Iio (1 : ℝ)) := by
  intro x hx
  -- On the subtype domain, `Function.extend` reduces to ordinary evaluation of `ω_*`.
  rw [Function.extend_val_apply hx]
  simp

/-- On `(-∞, 1)`, the derivative of `-x - log (1 - x)` is `-1 + (1 - x)⁻¹`. -/
private lemma selfConcordantOmegaStar_raw_hasDerivAt {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y : ℝ ↦ -y - Real.log (1 - y)) ((-1 : ℝ) + (1 - x)⁻¹) x := by
  have hx_ne : 1 - x ≠ 0 := by linarith
  have h_log :
      HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - x)⁻¹) x := by
    -- Differentiate `log (1 - y)` by composing with the affine map `y ↦ 1 - y`.
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).const_sub 1).log hx_ne
  -- Combining the `-y` and `-log (1 - y)` contributions gives the textbook derivative formula.
  simpa only [sub_neg_eq_add] using (hasDerivAt_neg' (x := x)).fun_sub h_log

/-- On `(-∞, 1)`, the derivative of `-1 + (1 - x)⁻¹` is `((1 - x)^2)⁻¹`. -/
private lemma selfConcordantOmegaStar_raw_deriv_hasDerivAt {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) + (1 - y)⁻¹) (((1 - x) ^ 2)⁻¹) x := by
  have hx_ne : 1 - x ≠ 0 := by linarith
  have h_inv :
      HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹) (1 / (1 - x) ^ 2) x := by
    -- The derivative of the inverse picks up two minus signs, so the result is positive.
    simpa only [id_eq, neg_neg] using ((hasDerivAt_id x).const_sub 1).fun_inv hx_ne
  -- Adding the constant `-1` does not change the derivative.
  simpa only [zero_add, one_div] using (hasDerivAt_const x (-1 : ℝ)).fun_add h_inv

/-- The scalar function `x ↦ -x - log (1 - x)` is convex on `(-∞, 1)`. -/
private lemma selfConcordantOmegaStar_raw_convexOn :
    ConvexOn ℝ (Set.Iio (1 : ℝ))
      (fun x : ℝ ↦ -x - Real.log (1 - x)) := by
  -- The same second-derivative criterion applies on the left-open interval.
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Iio (1 : ℝ))
    (f' := fun x : ℝ ↦ (-1 : ℝ) + (1 - x)⁻¹)
    (f'' := fun x : ℝ ↦ ((1 - x) ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · intro x hx
    -- The first derivative witness supplies continuity on the domain.
    exact (selfConcordantOmegaStar_raw_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    -- Since `(-∞, 1)` is open, the within-derivative matches the ordinary derivative.
    simpa [interior_Iio] using
      (selfConcordantOmegaStar_raw_hasDerivAt (by simpa [interior_Iio] using hx)).hasDerivWithinAt
  · intro x hx
    -- Apply the same open-set reduction to the derivative formula.
    simpa [interior_Iio] using
      (selfConcordantOmegaStar_raw_deriv_hasDerivAt
        (by simpa [interior_Iio] using hx)).hasDerivWithinAt
  · intro x hx
    have hx_pos : 0 < 1 - x := by
      have : x < 1 := by simpa [interior_Iio] using hx
      linarith
    -- Again the second derivative is the reciprocal of a positive square.
    have hx_sq_pos : 0 < (1 - x) ^ 2 := by positivity
    have hx_inv_pos : 0 < (((1 - x) ^ 2)⁻¹ : ℝ) := by positivity
    exact le_of_lt hx_inv_pos

/-- The zero-default extension of the self-concordant auxiliary function `ω` is convex on
`(-1, ∞)`. -/
theorem selfConcordantOmega_convexOn :
    ConvexOn ℝ (Set.Ioi (-1 : ℝ))
      (Function.extend Subtype.val ω 0) := by
  -- Prove convexity for the raw scalar formula, then transport it back to the owner-level view.
  refine selfConcordantOmega_raw_convexOn.congr ?_
  intro x hx
  symm
  exact selfConcordantOmega_extend_eqOn_raw hx

/-- The zero-default extension of the companion self-concordant auxiliary function `ω_*` is
convex on `(-∞, 1)`. -/
theorem selfConcordantOmegaStar_convexOn :
    ConvexOn ℝ (Set.Iio (1 : ℝ))
      (Function.extend Subtype.val ω_* 0) := by
  -- Repeat the same transport step for `ω_*` after proving convexity of the raw formula.
  refine selfConcordantOmegaStar_raw_convexOn.congr ?_
  intro x hx
  symm
  exact selfConcordantOmegaStar_extend_eqOn_raw hx

end

end
