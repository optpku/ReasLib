/-
Copyright (c) 2024 Yuxuan Wu, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxuan Wu, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Weighted potential estimates

A weighted one-step inequality bounds the sum of the weighted gap and the
current potential by the initial potential. For a nonincreasing real sequence,
summing bounds by successive potential drops gives an upper bound with
denominator `c * (k + 1)` when the terminal potential is nonnegative.

The module also bounds an estimating function by its initial value plus the
accumulated weight times a fixed comparison function, pointwise on the
specified set.
-/

@[expose] public section

/-- A weighted one-step potential estimate accumulates from a zero initial coefficient.
No positivity of the weights or potentials is needed for this multiplied bound. -/
theorem weighted_potential_le_initial {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {g V A B : ℕ → 𝕜} (hinit : B 0=0) (hgap : ∀ n, 0 ≤ g (n+1))
    (hrec : ∀ n, A (n+1)*B (n+1) ≤ A n)
    (hstep : ∀ n, A n*(g (n+1)-B n*g n) ≤ V n-V (n+1)) (k : ℕ) :
    A k*g (k+1)+V (k+1) ≤ V 0 := by
  induction k with
  | zero =>
    have hs := hstep 0
    simp only [hinit, zero_mul, sub_zero] at hs
    exact (le_sub_iff_add_le).mp hs
  | succ n ih =>
    have hs := hstep (n+1)
    have hm := mul_le_mul_of_nonneg_right (hrec n) (hgap n)
    rw [mul_sub, ← mul_assoc] at hs
    calc
      _ = (A (n+1)*g (n+1+1)-A (n+1)*B (n+1)*g (n+1))+
          (A (n+1)*B (n+1)*g (n+1)+V (n+1+1)) := by abel
      _ ≤ (V (n+1)-V (n+1+1))+
          (A (n+1)*B (n+1)*g (n+1)+V (n+1+1)) := add_le_add hs le_rfl
      _ = A (n+1)*B (n+1)*g (n+1)+V (n+1) := by abel
      _ ≤ A n*g (n+1)+V (n+1) := add_le_add hm le_rfl
      _ ≤ V 0 := ih

open scoped BigOperators

/-- A decreasing sequence controlled by one-step potential drops has an inverse-time bound.
Only the terminal potential must be nonnegative; the sequence itself may have either sign. -/
theorem Antitone.le_div_mul_succ_of_mul_le_sub {u V : ℕ → ℝ} (hu : Antitone u)
    {c : ℝ} (hc : 0 < c) (k : ℕ) (hstep : ∀ i ≤ k, c * u i ≤ V i - V (i + 1)) (hV : 0 ≤ V (k + 1)) :
    u k ≤ V 0 / (c * ((k : ℝ) + 1)) := by
  have havg := Finset.card_nsmul_le_sum (Finset.range (k + 1)) u (u k)
    (fun i hi => hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at havg
  have hsum : c * (∑ i ∈ Finset.range (k + 1), u i) ≤ V 0 - V (k + 1) := by
    calc
      _ = ∑ i ∈ Finset.range (k + 1), c * u i := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), (V i - V (i + 1)) :=
        Finset.sum_le_sum (fun i hi => hstep i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ = _ := Finset.sum_range_sub' V (k + 1)
  have hm := mul_le_mul_of_nonneg_left havg hc.le
  have hpos : 0 < c * ((k : ℝ) + 1) := by positivity
  apply (le_div_iff₀ hpos).mpr
  nlinarith [hm, hsum]

-- Proof sketch: argue by induction on `k`. The base case uses `A 0 = 0`. For the inductive step,
-- combine the one-step estimate `ψ (k + 1) x ≤ ψ k x + a k * hatF x` with the inductive
-- hypothesis and then rewrite the coefficient of `hatF x` using `A (k + 1) = A k + a k`.
/-- If the accumulated weights start at `A 0 = 0` and satisfy
`A (k + 1) = A k + a k`, the one-step upper estimates
`ψ (k + 1) x ≤ ψ k x + a k * hatF x` on `Q` imply
`ψ k x ≤ A k * hatF x + ψ 0 x` for every `k` and every `x ∈ Q`. -/
theorem estimating_function_le_mul_add_initial
    {X : Type*} {α : Type*} [Semiring α] [PartialOrder α] [IsOrderedRing α]
    {Q : Set X} {hatF : X → α} {ψ : ℕ → X → α} {A a : ℕ → α}
    (hA0 : A 0 = 0)
    (hA_succ : ∀ k : ℕ, A (k + 1) = A k + a k)
    (hpsi_succ : ∀ k : ℕ, ∀ ⦃x : X⦄, x ∈ Q → ψ (k + 1) x ≤ ψ k x + a k * hatF x)
    (k : ℕ) (x : X) (hx : x ∈ Q) :
    ψ k x ≤ A k * hatF x + ψ 0 x := by
  induction k with
  | zero =>
      simp [hA0]
  | succ k ih =>
      calc
        ψ (k + 1) x ≤ ψ k x + a k * hatF x := hpsi_succ k hx
        _ ≤ (A k * hatF x + ψ 0 x) + a k * hatF x := add_le_add ih le_rfl
        _ = A k * hatF x + a k * hatF x + ψ 0 x := by ac_rfl
        _ = (A k + a k) * hatF x + ψ 0 x := by rw [← add_mul]
        _ = A (k + 1) * hatF x + ψ 0 x := by rw [hA_succ]
