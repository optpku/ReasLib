/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Order.OrderClosed
public import ReasLib.Algebra.Factorial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Iterated derivatives on a closed interval

Within-iterated derivatives and ordinary iterated derivatives agree at interior points of a
closed interval whenever the function is smooth enough on the whole interval.
-/

open Set SignType

/-- If `f : ℝ → ℝ` is `ContDiffOn ℝ (n+1)` on `Set.Icc x0 x` and `x0 < x`, then the `k`-th
iterated derivative of `f` within `Set.Icc x0 x` at an interior point `c ∈ Set.Ioo x0 x` equals
the ordinary `k`-th iterated derivative, for every `k ≤ n+1`. -/
public theorem iteratedDerivWithin_eq_iteratedDeriv_Icc {f : ℝ → ℝ} {x0 x c : ℝ} {k n : ℕ}
    (hx0x : x0 < x) (hc : c ∈ Set.Ioo x0 x)
    (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x)) (hk : k ≤ n + 1) :
    iteratedDerivWithin k f (Set.Icc x0 x) c = iteratedDeriv k f c := by
  have hcIcc : c ∈ Set.Icc x0 x := Set.Ioo_subset_Icc_self hc
  have hcontWithin : ContDiffWithinAt ℝ (n + 1) f (Set.Icc x0 x) c :=
    hcont.contDiffWithinAt hcIcc
  have hcontAt : ContDiffAt ℝ (n + 1) f c :=
    (contDiffWithinAt_iff_contDiffAt (Icc_mem_nhds hc.1 hc.2)).1 hcontWithin
  exact
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx0x)
      (hcontAt.of_le (by exact_mod_cast hk)) hcIcc

@[expose] public section

namespace ReasLib

/-- The iterated derivative of a shifted real monomial has a falling-product coefficient. -/
lemma iteratedDeriv_sub_pow
    (n k : ℕ) (a x : ℝ) :
    iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x =
      Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k) := by
  have hComp :=
    congrArg (fun g : ℝ → ℝ => g x)
      (iteratedDeriv_comp_add_const k (fun z : ℝ => z ^ n) (-a))
  have hPow :
      iteratedDeriv k (fun z : ℝ => z ^ n) (x + (-a)) =
        Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x + (-a)) ^ (n - k) := by
    calc
      iteratedDeriv k (fun z : ℝ => z ^ n) (x + (-a))
          = (deriv^[k] (fun z : ℝ => z ^ n)) (x + (-a)) := by
              rw [iteratedDeriv_eq_iterate]
      _ = Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x + (-a)) ^ (n - k) := by
            simpa using iter_deriv_pow n (x + (-a)) k
  calc
    iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x
        = iteratedDeriv k (fun y : ℝ => (y + (-a)) ^ n) x := by
            simp [sub_eq_add_neg]
    _ = iteratedDeriv k (fun z : ℝ => z ^ n) (x + (-a)) := by
          simpa [sub_eq_add_neg] using hComp
    _ = Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x + (-a)) ^ (n - k) := hPow
    _ = Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k) := by
          simp [sub_eq_add_neg]

/-- A constant multiple of a shifted real monomial has the correspondingly scaled iterated derivative. -/
lemma iteratedDeriv_const_mul_sub_pow
    (n k : ℕ) (a c x : ℝ) :
    iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
      c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) := by
  have hContDiff : ContDiff ℝ ⊤ (fun y : ℝ => (y - a) ^ n) := by
    exact (contDiff_id.sub contDiff_const).pow n
  have hContDiffAtK : ContDiffAt ℝ (k : WithTop ℕ∞) (fun y : ℝ => (y - a) ^ n) x := by
    exact hContDiff.contDiffAt.of_le le_top
  have hConstMul :
      iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
        c * iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x :=
    iteratedDeriv_const_mul (x := x) (n := k) (f := fun y : ℝ => (y - a) ^ n) c hContDiffAtK
  calc
    iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x
        = c * iteratedDeriv k (fun y : ℝ => (y - a) ^ n) x := hConstMul
    _ = c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) := by
          rw [iteratedDeriv_sub_pow n k a x]

/-- A scaled shifted real monomial is smooth, with factorial-ratio derivatives through its degree and zero derivatives above its degree. -/
theorem iteratedDeriv_const_mul_sub_pow_spec
    (n : ℕ) (a c : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => c * (x - a) ^ n) ∧
      (∀ k : ℕ, k ≤ n →
        ∀ x : ℝ,
          iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x =
            c * ((Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (x - a) ^ (n - k)) ∧
      (∀ k : ℕ, n < k →
        ∀ x : ℝ,
          iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x = 0) := by
  constructor
  · exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow n)
  constructor
  · intro k hk x
    calc
      iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x
          = c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) :=
            iteratedDeriv_const_mul_sub_pow n k a c x
      _ = c * (((Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (x - a) ^ (n - k)) := by
            rw [prod_range_sub_natCast_eq_factorial_div n hk]
      _ = c * ((Nat.factorial n : ℝ) / (Nat.factorial (n - k) : ℝ)) * (x - a) ^ (n - k) := by
            rw [mul_assoc]
  · intro k hnk x
    calc
      iteratedDeriv k (fun y : ℝ => c * (y - a) ^ n) x
          = c * (Finset.prod (Finset.range k) (fun i => ((n : ℝ) - i)) * (x - a) ^ (n - k)) :=
            iteratedDeriv_const_mul_sub_pow n k a c x
      _ = 0 := by
            rw [prod_range_sub_natCast_eq_zero n hnk]
            simp

end ReasLib
