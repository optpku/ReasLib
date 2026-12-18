/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak duality for a linearly constrained quadratic plus separable cubics

Both programs use the minimization convention. The sum of the costs is
bounded below by the quadratic form and the cubic Bregman remainder.
-/

@[expose] public section

noncomputable section

namespace CubicProgram


variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def form (C : ι → ι → ℝ) (x z : ι → ℝ) := ∑ i, x i * ∑ j, C i j * z j

def primal (C : ι → ι → ℝ) (d e x : ι → ℝ) :=
  form C x x + ∑ i, (d i * x i^3 + e i * x i)

def dual (C : ι → ι → ℝ) (d : ι → ℝ) (b y : κ → ℝ) (z : ι → ℝ) :=
  form C z z + (∑ i, 2 * d i * z i^3) - ∑ j, b j * y j

def Feasible (A : κ → ι → ℝ) (b : κ → ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ j, b j ≤ ∑ i, A j i * x i)

def DualFeasible (A : κ → ι → ℝ) (C : ι → ι → ℝ) (d e : ι → ℝ)
    (y : κ → ℝ) (z : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ (∀ i, 0 ≤ z i) ∧
    ∀ i, (∑ j, A j i * y j) ≤ 2 * (∑ k, C i k * z k) + 3 * d i * z i^2 + e i

theorem form_diff {C : ι → ι → ℝ} (hs : ∀ i j, C i j = C j i) (x z : ι → ℝ) :
    form C (x-z) (x-z) = form C x x + form C z z - 2 * form C x z := by
  have hc : form C z x = form C x z := by
    simp only [form, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  simp only [form, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib] at *
  linarith

theorem weak_duality {A : κ → ι → ℝ} {C : ι → ι → ℝ} {b y : κ → ℝ}
    {d e x z : ι → ℝ} (hs : ∀ i j, C i j = C j i)
    (hp : ∀ v, 0 ≤ form C v v) (hd : ∀ i, 0 ≤ d i)
    (h : Feasible A b x) (g : DualFeasible A C d e y z) :
    0 ≤ primal C d e x + dual C d b y z := by
  have hl : (∑ j, b j * y j) ≤ ∑ i, x i * ∑ j, A j i * y j := by
    calc
      _ ≤ ∑ j, (∑ i, A j i * x i) * y j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.2 j) (g.1 j)
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hu : (∑ i, x i * ∑ j, A j i * y j) ≤ 2 * form C x z +
      (∑ i, (d i * x i^3 + e i * x i)) + ∑ i, 2 * d i * z i^3 := by
    rw [form, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hc := mul_nonneg (mul_nonneg (hd i) (sq_nonneg (x i-z i)))
      (add_nonneg (h.1 i) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (g.2.1 i)))
    linarith only [hc, mul_le_mul_of_nonneg_left (g.2.2 i) (h.1 i)]
  have hq := hp (x-z)
  rw [form_diff hs] at hq
  unfold primal dual
  linarith only [hq, hl.trans hu]

end CubicProgram
