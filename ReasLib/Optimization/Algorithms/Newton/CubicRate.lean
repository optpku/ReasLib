/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Newton.CubicEntry
public import ReasLib.Optimization.Algorithms.Newton.QuadraticModel.Estimates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Objective bound for convex cubic regularization

Choose the trial fraction 3/(k+4) at positive iterations. This avoids division
by objective gaps and also covers a sequence that has already attained its infimum.
-/

@[expose] public section

noncomputable section

namespace CubicComparison

/-- Minimizing the Taylor model with the Hessian Lipschitz constant gives
the global trial inequality. -/
theorem Model.of_minimizes
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : ℕ → E} {L : NNReal}
    (hf : f ∈ C22[L])
    (hm : ∀ k, IsMinOn (fun y => secondOrderTaylorModelAt f (x k) y +
      (L : ℝ) / 6 * ‖y - x k‖ ^ 3) Set.univ (x (k+1))) :
    Model f x L := by
  intro k y
  have ht := HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le hf (x k)
  have hi : secondOrderTaylorModelAt f (x k) (x (k+1)) +
      (L : ℝ) / 6 * ‖x (k+1) - x k‖ ^ 3 ≤ secondOrderTaylorModelAt f (x k) y +
      (L : ℝ) / 6 * ‖y - x k‖ ^ 3 := hm k (Set.mem_univ y)
  linarith only [hi, (abs_le.mp (ht y)).1, (abs_le.mp (ht (x (k+1)))).2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : ℕ → E} {z : E} {K D : ℝ}

omit [NormedSpace ℝ E] in
/-- Testing the previous point gives monotonicity. -/
theorem Model.antitone (h : Model f x K) : Antitone (fun i => f (x i)) := by
  apply antitone_nat_of_succ_le
  intro k
  simpa using h k (x k)

/-- Test a convex combination with any comparison point. -/
theorem Model.segment (h : Model f x K) (hc : ConvexOn ℝ Set.univ f)
    (k : ℕ) (z : E) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    f (x (k+1)) - f z ≤ (1 - a) * (f (x k) - f z) + K / 3 * a ^ 3 * ‖x k - z‖ ^ 3 := by
  have hv := hc.2 (Set.mem_univ (x k)) (Set.mem_univ z) (sub_nonneg.mpr ha.2) ha.1
    (by ring : 1 - a + a = 1)
  rw [smul_eq_mul, smul_eq_mul] at hv
  have ht := h k ((1 - a) • x k + a • z)
  rw [show (1 - a) • x k + a • z - x k = a • (z - x k) by module,
    norm_smul, Real.norm_of_nonneg ha.1, norm_sub_rev z] at ht
  linarith only [ht, hv]

private theorem trial_estimate {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    (1 - 3 / r) * (9 * b / r ^ 2) + b / 3 * (3 / r) ^ 3 ≤ 9 * b / (r + 1) ^ 2 := by
  field_simp
  nlinarith only [hb, mul_nonneg hb hr.le]

/-- Bound for every positive iterate using a radius bound on the initial sublevel set.
The comparison point need not attain the infimum. -/
theorem Model.gap_le_inverse_square (h : Model f x K) (hc : ConvexOn ℝ Set.univ f)
    (hK : 0 ≤ K) (hb : ∀ y, f y ≤ f (x 0) → ‖y - z‖ ≤ D) (k : ℕ) (hk : 1 ≤ k) :
    f (x k) - f z ≤ 9 * K * D ^ 3 / ((k : ℝ) + 4) ^ 2 := by
  have hd (i : ℕ) := hb (x i) (h.antitone (Nat.zero_le i))
  have hp := (norm_nonneg _).trans (hd 0)
  induction k, hk using Nat.le_induction with
  | base =>
    have ht := h 0 z
    rw [norm_sub_rev z] at ht
    norm_num
    linarith only [ht, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hd 0) 3) hK, mul_nonneg hK (pow_nonneg hp 3)]
  | succ k _ ih =>
    let r := (k : ℝ) + 4
    have hr : 0 < r := by unfold r; positivity
    have ha : 3 / r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ hr).mpr (by unfold r; linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    refine (h.segment hc k z ha).trans ?_
    have hu := add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha.2))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd k) 3)
        (show 0 ≤ K / 3 * (3 / r) ^ 3 by positivity))
    refine hu.trans ?_
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 4 = r + 1 by unfold r; ring]
    have ht := trial_estimate hr (show 0 ≤ K * D ^ 3 by positivity)
    rw [← mul_assoc (9 : ℝ) K (D ^ 3)] at ht
    rw [show K / 3 * (3 / r) ^ 3 * D ^ 3 = K * D ^ 3 / 3 * (3 / r) ^ 3 by ring]
    exact ht

end CubicComparison
