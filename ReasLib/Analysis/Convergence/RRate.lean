/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Root rates of convergence

The order-`p` root rate is the limsup of the norm errors raised to
`1 / (k + 1)` for `p = 1` or `1 / p^(k + 1)` for `p > 1`.
The first and second root rates classify linear and quadratic R-convergence
and their faster and slower variants for sequences with the stated limit.
A separate global geometric bound gives convergence and summability
of the norm errors.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 1.5.
-/

@[expose] public section

noncomputable section

open Filter

universe u

section ConvergenceRates

variable {E : Type u} [NormedAddCommGroup E]

/-- An admissible order for the `R_p` rate is a real number equal to or strictly greater than one. -/
def RRateOrder : Type :=
  { p : ℝ // p = 1 ∨ 1 < p }

namespace RRateOrder

/-- An admissible `R`-rate order coerces to its underlying real value. -/
instance instCoeOutReal : CoeOut RRateOrder ℝ := ⟨Subtype.val⟩

/-- The first-order `R`-rate parameter. -/
def one : RRateOrder :=
  ⟨1, Or.inl rfl⟩

/-- Any real parameter strictly larger than `1` defines a valid higher-order `R`-rate. -/
def ofGtOne (p : ℝ) (hp : 1 < p) : RRateOrder :=
  ⟨p, Or.inr hp⟩

/-- The quadratic `R`-rate parameter. -/
def two : RRateOrder :=
  ofGtOne 2 one_lt_two

/-- The numeral `1` denotes the first-order `R`-rate parameter. -/
instance instOfNatOne : OfNat RRateOrder 1 := ⟨one⟩
/-- The numeral `2` denotes the second-order `R`-rate parameter. -/
instance instOfNatTwo : OfNat RRateOrder 2 := ⟨two⟩

/-- The real value of an admissible `R`-rate order satisfies `p = 1` or `p > 1`. -/
theorem eq_one_or_one_lt (p : RRateOrder) : (p : ℝ) = 1 ∨ 1 < (p : ℝ) :=
  p.property

/-- The real value of the first-order `R`-rate parameter is `1`. -/
@[simp] theorem coe_one : ((1 : RRateOrder) : ℝ) = 1 := rfl

/-- The real value of the second-order `R`-rate parameter is `2`. -/
@[simp] theorem coe_two : ((2 : RRateOrder) : ℝ) = 2 := rfl

end RRateOrder

/-- The exponent at positive index `k + 1` is the reciprocal of that index at order one
and the reciprocal of `p ^ (k + 1)` at higher order. -/
def rRateExponent (p : RRateOrder) (k : ℕ) : ℝ :=
  if (p : ℝ) = 1 then
    1 / (k + 1 : ℝ)
  else
    1 / ((p : ℝ) ^ (k + 1 : ℕ))

/-- The `R`-rate exponent at positive index `k + 1` has separate formulas for order one and higher orders. -/
theorem rRateExponent_eq (p : RRateOrder) (k : ℕ) :
    rRateExponent p k =
      if (p : ℝ) = 1 then 1 / (k + 1 : ℝ) else 1 / ((p : ℝ) ^ (k + 1 : ℕ)) := rfl

/-- The `R`-rate exponent is positive at every admissible order and index. -/
private theorem rRateExponent_pos (p : RRateOrder) (k : ℕ) :
    0 < rRateExponent p k := by
  rw [rRateExponent_eq]
  split_ifs with hp
  · positivity
  · have hp' : 1 < (p : ℝ) := (RRateOrder.eq_one_or_one_lt p).resolve_left hp
    positivity

/-- The `R`-rate exponent is nonnegative at every admissible order and index. -/
theorem rRateExponent_nonneg (p : RRateOrder) (k : ℕ) :
    0 ≤ rRateExponent p k :=
  le_of_lt (rRateExponent_pos p k)

/-- The `R_p` rate of `x` at `xStar` is the real limsup of the norm errors raised to the
order-dependent exponents at positive indices `k + 1`, for order `p = 1` or `p > 1`.
Convergence classifications additionally require convergence to `xStar`. -/
def rRate (p : RRateOrder) (x : ℕ → E) (xStar : E) : ℝ :=
  Filter.limsup
    (fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent p k))
    atTop

/-- The `R_p` rate equals the real limsup of the powered norm errors. -/
theorem rRate_eq_limsup (p : RRateOrder) (x : ℕ → E) (xStar : E) :
    rRate p x xStar =
      Filter.limsup
        (fun k ↦ Real.rpow (‖x k - xStar‖) (rRateExponent p k))
        atTop := rfl

/-- For a sequence converging to `xStar`, the `R`-rate is nonnegative at every
admissible order. The powered norm errors are nonnegative and eventually bounded above. -/
theorem rRate_nonneg_of_tendsto
    {x : ℕ → E} {xStar : E} (p : RRateOrder)
    (hxTendsto : Tendsto x atTop (nhds xStar)) :
    0 ≤ rRate p x xStar := by
  have hxNorm :
      Tendsto (fun k : ℕ ↦ ‖x k - xStar‖) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hxTendsto
    exact hxTendsto
  have hrootBound :
      Filter.IsBoundedUnder
        (fun a b : ℝ ↦ a ≤ b)
        atTop
        (fun k : ℕ ↦ Real.rpow (‖x k - xStar‖) (rRateExponent p k)) := by
    change
      ∃ b : ℝ,
        ∀ᶠ k in atTop, Real.rpow (‖x k - xStar‖) (rRateExponent p k) ≤ b
    refine ⟨1, ?_⟩
    have hltOne : ∀ᶠ k in atTop, ‖x k - xStar‖ < 1 :=
      hxNorm.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hltOne] with k hk
    exact Real.rpow_le_one (norm_nonneg _) hk.le (rRateExponent_nonneg p k)
  -- Rewrite to the defining limsup and use the pointwise nonnegativity of the root terms.
  rw [rRate_eq_limsup]
  refine le_limsup_of_le hrootBound ?_
  · intro a ha
    rcases ha.exists with ⟨n, hn⟩
    exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn

/-- A constant sequence at `xStar` has zero `R`-rate at every admissible order. -/
theorem rRate_const (p : RRateOrder) (xStar : E) :
    rRate p (fun _ : ℕ ↦ xStar) xStar = 0 := by
  rw [rRate_eq_limsup]
  have hzero :
      (fun k : ℕ ↦ Real.rpow ‖xStar - xStar‖ (rRateExponent p k)) =
        fun _ : ℕ ↦ (0 : ℝ) := by
    funext k
    rw [sub_self, norm_zero]
    exact Real.zero_rpow (rRateExponent_pos p k).ne'
  rw [hzero, Filter.limsup_const]

/-- A sequence is `R`-superlinearly convergent to `xStar` when it converges to `xStar` and
its order-1 `R`-rate is zero. -/
def rSuperlinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  Tendsto x atTop (nhds xStar) ∧ rRate 1 x xStar = 0

/-- `R`-superlinear convergence is equivalent to convergence with `R₁ = 0`. -/
theorem rSuperlinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rSuperlinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ rRate 1 x xStar = 0 :=
  Iff.rfl

/-- `R`-superlinear convergence implies ordinary convergence to the same limit. -/
theorem rSuperlinearConvergenceTo.tendsto
    {x : ℕ → E} {xStar : E} (h : rSuperlinearConvergenceTo x xStar) :
    Tendsto x atTop (nhds xStar) :=
  h.1

/-- A sequence converges linearly to `xStar` when its errors admit a global geometric bound
`‖x k - xStar‖ ≤ C * q ^ k` for every natural index `k`, with `C ≥ 0` and `0 < q < 1`. -/
def LinearlyConvergesTo (x : ℕ → E) (xStar : E) : Prop :=
  ∃ C q : ℝ,
    0 ≤ C ∧
      q ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ k : ℕ, ‖x k - xStar‖ ≤ C * q ^ k

/-- Linear convergence to `xStar` is equivalent to the existence of a single pair of real
constants `C ≥ 0` and `0 < q < 1` bounding every norm error by `C * q ^ k`. -/
theorem linearlyConvergesTo_iff (x : ℕ → E) (xStar : E) :
    LinearlyConvergesTo x xStar ↔
      ∃ C q : ℝ,
        0 ≤ C ∧
          q ∈ Set.Ioo (0 : ℝ) 1 ∧
          ∀ k : ℕ, ‖x k - xStar‖ ≤ C * q ^ k :=
  Iff.rfl

/-- A global geometric error bound with nonnegative coefficient `C` and factor
`q ∈ Set.Ioo 0 1` gives linear convergence to `xStar`. -/
theorem LinearlyConvergesTo.of_geometric_bound {x : ℕ → E} {xStar : E} {C q : ℝ}
    (hC : 0 ≤ C) (hq : q ∈ Set.Ioo 0 1) (hx : ∀ k, ‖x k - xStar‖ ≤ C * q ^ k) :
    LinearlyConvergesTo x xStar :=
  (linearlyConvergesTo_iff x xStar).2 ⟨C, q, hC, hq, hx⟩

/-- A sequence with a global geometric bound on its norm errors converges to its reference
point and has summable norm errors. -/
theorem linearlyConvergesTo_tendsto_and_summableErrorNorm
    {x : ℕ → E} {xStar : E}
    (hlinear : LinearlyConvergesTo x xStar) :
    Tendsto x atTop (nhds xStar) ∧ Summable (fun k ↦ ‖x k - xStar‖) := by
  rcases (linearlyConvergesTo_iff x xStar).1 hlinear with ⟨C, q, _, hq, hbound⟩
  have hq_nonneg : 0 ≤ q := le_of_lt hq.1
  have hgeomSummable : Summable (fun k : ℕ ↦ C * q ^ k) := by
    exact (summable_geometric_of_lt_one hq_nonneg hq.2).mul_left C
  have hgeomTendsto : Tendsto (fun k : ℕ ↦ C * q ^ k) atTop (nhds 0) := by
    -- The geometric majorant tends to zero because `0 ≤ q < 1`.
    have hpowTendsto : Tendsto (fun k : ℕ ↦ q ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq.2
    simpa using (tendsto_const_nhds.mul hpowTendsto)
  have herrTendsto : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (nhds 0) := by
    -- Squeeze the error norms between `0` and the geometric majorant.
    exact
      squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) (Eventually.of_forall hbound)
        hgeomTendsto
  constructor
  · -- Convergence in norm is exactly convergence to `xStar`.
    exact (tendsto_iff_norm_sub_tendsto_zero).2 herrTendsto
  · -- The same geometric majorant also makes the error norms summable.
    exact Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) hbound hgeomSummable

/-- At-least-linear `R`-convergence means convergence to `xStar` with `R₁ < 1`.
This includes both the strict `R`-linear case `0 < R₁ < 1` and the faster case `R₁ = 0`. -/
def rAtLeastLinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  Tendsto x atTop (nhds xStar) ∧ rRate 1 x xStar < 1

/-- At-least-linear `R`-convergence is equivalent to convergence with `R₁ < 1`. -/
theorem rAtLeastLinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rAtLeastLinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ rRate 1 x xStar < 1 :=
  Iff.rfl

/-- A sequence is `R`-linearly convergent to `xStar` when the first `R`-rate lies strictly
between `0` and `1` and the sequence converges to `xStar`.
The positive lower bound excludes the `R`-superlinear case. -/
def rLinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  Tendsto x atTop (nhds xStar) ∧ 0 < rRate 1 x xStar ∧ rRate 1 x xStar < 1

/-- `R`-linear convergence is equivalent to convergence with `0 < R₁ < 1`. -/
theorem rLinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rLinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ 0 < rRate 1 x xStar ∧ rRate 1 x xStar < 1 :=
  Iff.rfl

/-- `R`-linear convergence implies ordinary convergence to the same limit. -/
theorem rLinearConvergenceTo.tendsto
    {x : ℕ → E} {xStar : E} (h : rLinearConvergenceTo x xStar) :
    Tendsto x atTop (nhds xStar) :=
  h.1

/-- A sequence is `R`-sublinearly convergent to `xStar` when `x` tends to `xStar` and `R₁ = 1`.
-/
def rSublinearConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  Tendsto x atTop (nhds xStar) ∧ rRate 1 x xStar = 1

/-- Convergence with first `R`-rate equal to one gives `R`-sublinear convergence. -/
theorem rSublinearConvergenceTo.intro
    {x : ℕ → E} {xStar : E} (tendsto : Tendsto x atTop (nhds xStar))
    (r1_eq_one : rRate 1 x xStar = 1) : rSublinearConvergenceTo x xStar :=
  ⟨tendsto, r1_eq_one⟩

/-- `R`-sublinear convergence implies ordinary convergence to the same limit. -/
theorem rSublinearConvergenceTo.tendsto
    {x : ℕ → E} {xStar : E} (h : rSublinearConvergenceTo x xStar) :
    Tendsto x atTop (nhds xStar) :=
  h.1

/-- Under `R`-sublinear convergence, the first `R`-rate equals `1`. -/
theorem rSublinearConvergenceTo.r1_eq_one
    {x : ℕ → E} {xStar : E} (h : rSublinearConvergenceTo x xStar) :
    rRate 1 x xStar = 1 :=
  h.2

/-- `R`-sublinear convergence is equivalent to convergence with `R₁ = 1`. -/
theorem rSublinearConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rSublinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ rRate 1 x xStar = 1 := by
  constructor
  · intro h
    exact ⟨h.tendsto, h.r1_eq_one⟩
  · rintro ⟨tendsto, r1_eq_one⟩
    exact ⟨tendsto, r1_eq_one⟩

/-- A sequence is `R`-superquadratically convergent to `xStar` when it converges to `xStar` and
its order-2 `R`-rate is zero. -/
def rSuperquadraticConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  Tendsto x atTop (nhds xStar) ∧ rRate 2 x xStar = 0

/-- `R`-superquadratic convergence is equivalent to convergence with `R₂ = 0`. -/
theorem rSuperquadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rSuperquadraticConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ rRate 2 x xStar = 0 :=
  Iff.rfl

/-- `R`-superquadratic convergence implies ordinary convergence to the same limit. -/
theorem rSuperquadraticConvergenceTo.tendsto
    {x : ℕ → E} {xStar : E} (h : rSuperquadraticConvergenceTo x xStar) :
    Tendsto x atTop (nhds xStar) :=
  h.1

/-- At-least-quadratic `R`-convergence means convergence to `xStar` with `R₂ < 1`.
This includes both the strict `R`-quadratic case `0 < R₂ < 1` and the faster case `R₂ = 0`. -/
def rAtLeastQuadraticConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  Tendsto x atTop (nhds xStar) ∧ rRate 2 x xStar < 1

/-- At-least-quadratic `R`-convergence is equivalent to convergence with `R₂ < 1`. -/
theorem rAtLeastQuadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rAtLeastQuadraticConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ rRate 2 x xStar < 1 :=
  Iff.rfl

/-- A sequence is `R`-quadratically convergent to `xStar` when the second `R`-rate lies
strictly between `0` and `1` and the sequence converges to `xStar`.
The positive lower bound excludes the `R`-superquadratic case. -/
def rQuadraticConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  Tendsto x atTop (nhds xStar) ∧ 0 < rRate 2 x xStar ∧ rRate 2 x xStar < 1

/-- `R`-quadratic convergence is equivalent to convergence with `0 < R₂ < 1`. -/
theorem rQuadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rQuadraticConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ 0 < rRate 2 x xStar ∧ rRate 2 x xStar < 1 :=
  Iff.rfl

/-- `R`-quadratic convergence implies ordinary convergence to the same limit. -/
theorem rQuadraticConvergenceTo.tendsto
    {x : ℕ → E} {xStar : E} (h : rQuadraticConvergenceTo x xStar) :
    Tendsto x atTop (nhds xStar) :=
  h.1

/-- A sequence is `R`-subquadratically convergent to `xStar` when `x` tends to `xStar` and
`1 ≤ R₂`. -/
def rSubquadraticConvergenceTo (x : ℕ → E) (xStar : E) : Prop :=
  Tendsto x atTop (nhds xStar) ∧ 1 ≤ rRate 2 x xStar

/-- Convergence with second `R`-rate at least one gives `R`-subquadratic convergence. -/
theorem rSubquadraticConvergenceTo.intro
    {x : ℕ → E} {xStar : E} (tendsto : Tendsto x atTop (nhds xStar))
    (one_le_r2 : 1 ≤ rRate 2 x xStar) : rSubquadraticConvergenceTo x xStar :=
  ⟨tendsto, one_le_r2⟩

/-- `R`-subquadratic convergence implies ordinary convergence to the same limit. -/
theorem rSubquadraticConvergenceTo.tendsto
    {x : ℕ → E} {xStar : E} (h : rSubquadraticConvergenceTo x xStar) :
    Tendsto x atTop (nhds xStar) :=
  h.1

/-- Under `R`-subquadratic convergence, the second `R`-rate is at least `1`. -/
theorem rSubquadraticConvergenceTo.one_le_r2
    {x : ℕ → E} {xStar : E} (h : rSubquadraticConvergenceTo x xStar) :
    1 ≤ rRate 2 x xStar :=
  h.2

/-- `R`-subquadratic convergence is equivalent to convergence with `1 ≤ R₂`. -/
theorem rSubquadraticConvergenceTo_iff (x : ℕ → E) (xStar : E) :
    rSubquadraticConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧ 1 ≤ rRate 2 x xStar := by
  constructor
  · intro h
    exact ⟨h.tendsto, h.one_le_r2⟩
  · rintro ⟨tendsto, one_le_r2⟩
    exact ⟨tendsto, one_le_r2⟩

end ConvergenceRates
