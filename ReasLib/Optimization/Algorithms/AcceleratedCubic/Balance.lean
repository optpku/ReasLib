/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.CubicGrowth
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Cumulative descent in cubic estimating sequences

The gradient pairing pays for moving the minimizer of the estimating
function. The exact cost is a cubic Bregman divergence based at the
**new** minimizer. Taking the signed sum lets progress at other steps
offset a local loss. No comparator is needed to compute the sum.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pairing minus the cost of moving the estimating-function minimizer
from `v` to `w`. Here `y` is the interpolation point and `z` the next iterate. -/
def balance (A c : ℝ) (o v w y z g : E) : ℝ :=
  A * inner ℝ g (y - z) - c * CubicGrowth.remainderAt o w v

/-- The signed step contribution is bounded by the increase in the
difference between the two sides of the estimating-sequence bound. -/
theorem balance_le {f ψ ψ' : E → ℝ} {x z o v w y g : E} {A a B c : ℝ}
    (hA : 0 ≤ A) (hB : B = A + a) (hy : B • y = A • x + a • v)
    (hs : f z + inner ℝ g (x - z) ≤ f x)
    (hu : ψ' v = ψ v + a * (f z + inner ℝ g (v - z)))
    (hc : ψ' v - ψ' w = c * CubicGrowth.remainderAt o w v) :
    balance B c o v w y z g ≤ ψ' w - B * f z - (ψ v - A * f x) := by
  have hp := congrArg (fun t => inner ℝ g t) hy
  unfold balance
  simp only [inner_add_right, inner_smul_right, inner_sub_right, hB] at hs hu hp ⊢
  linarith only [mul_le_mul_of_nonneg_left hs hA, hu, hp, hc]

/-- A bound on the total contribution, with indexing starting at step one. -/
theorem balance_sum_le (gap b : ℕ → ℝ) (h₁ : 0 ≤ gap 1) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ j, 1 ≤ j → j < k → b j ≤ gap (j+1) - gap j) :
    (∑ i ∈ Finset.range (k-1), b (i+1)) ≤ gap k := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h₁
  | succ n hn ih =>
    rw [show n + 1 - 1 = n - 1 + 1 by omega, Finset.sum_range_succ, Nat.sub_add_cancel hn]
    exact (add_le_add (ih fun j hj hj' => h j hj (by omega)) (h n hn (by omega))).trans
      (by linarith)

/-- Recovering an inverse-cubic bound only needs the *sum* of the balances. -/
theorem gap_of_balance {k : ℕ} (hk : 1 ≤ k) {A F G U L c r s : ℝ}
    (hA : A = (k : ℝ) * (k + 1) * (k + 2) / 6)
    (hu : U ≤ A * G + (c + 2/9) * L * r^3)
    (hs : s ≤ U - A * F) :
    F - G ≤ ((6*c + 4/3) * L * r^3 - 6*s) /
      ((k:ℝ) * (k + 1) * (k + 2)) := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  apply (le_div_iff₀ (by positivity)).mpr
  rw [hA] at hu hs
  linarith only [hu, hs]

end AcceleratedCubic
