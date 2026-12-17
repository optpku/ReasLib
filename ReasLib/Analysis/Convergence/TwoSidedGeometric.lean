/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convergence.RRate
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-sided geometric estimates and the R-linear rate

The bounds can start at an arbitrary index. The last theorem allows a
nonincreasing error proxy to make progress only once every two steps.
-/

public section

open Filter

namespace RRate

variable {E : Type*} [NormedAddCommGroup E]

/-- Taking the root with exponent `1 / (n+1)` removes a positive constant
factor from a geometric sequence. -/
theorem tendsto_root_geometric {C q : ℝ} (hC : 0 < C) (hq : 0 < q) :
    Tendsto (fun n : ℕ => Real.rpow (C * q^(n+1)) (1 / (n+1 : ℝ))) atTop (nhds q) := by
  have ht : Tendsto (fun n : ℕ => Real.rpow C (1 / (n+1 : ℝ))) atTop (nhds 1) :=
    ((Real.continuous_const_rpow hC.ne').tendsto' 0 1 (Real.rpow_zero C)).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' := ht.mul_const q
  rw [one_mul] at ht'
  apply ht'.congr'
  filter_upwards with n
  change C ^ (1 / (n+1 : ℝ)) * q = (C * q^(n+1)) ^ (1 / (n+1 : ℝ))
  rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast_mul hq.le,
    Nat.cast_add, Nat.cast_one, one_div, mul_inv_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0),
    Real.rpow_one]

/-- Positive geometric upper and lower bounds on the tail bound the
first-order R-rate from both sides. -/
theorem bounds_of_geometric {x : ℕ → E} {p : E} {a b r s : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s) (hlt : s < 1)
    (h : ∀ i : ℕ, a*r^i ≤ ‖x (N+i) - p‖ ∧ ‖x (N+i) - p‖ ≤ b*s^i) :
    Tendsto x atTop (nhds p) ∧ r ≤ rRate 1 x p ∧ rRate 1 x p ≤ s := by
  let A := a / r^(N+1)
  let B := b / s^(N+1)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hh : ∀ᶠ i : ℕ in atTop, A*r^(i+1) ≤ ‖x i-p‖ ∧ ‖x i-p‖ ≤ B*s^(i+1) := by
    filter_upwards [eventually_ge_atTop N] with i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    unfold A B
    rw [show N+j+1 = N+1+j by omega, pow_add r (N+1) j, pow_add s (N+1) j, ← mul_assoc, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity : r^(N+1) ≠ 0),
      div_mul_cancel₀ _ (by positivity : s^(N+1) ≠ 0)]
    exact h j
  have hconv : Tendsto (fun i : ℕ => B*s^(i+1)) atTop (nhds 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hlt).comp
      (tendsto_add_atTop_nat 1)).const_mul B)
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (hh.mono fun _ he => he.2) hconv), ?_⟩
  let e (i : ℕ) := Real.rpow (‖x i - p‖) (1 / (i+1 : ℝ))
  have he : rRate 1 x p = limsup e atTop := by
    simp only [rRate, e, rRateExponent, RRateOrder.coe_one, if_true]
  have h₁ := tendsto_root_geometric hA hr
  have h₂ := tendsto_root_geometric hB hs
  have hl : (fun i : ℕ => Real.rpow (A * r^(i+1)) (1 / (i+1 : ℝ))) ≤ᶠ[atTop] e := by
    filter_upwards [hh] with i hi
    exact Real.rpow_le_rpow (by positivity) hi.1 (by positivity)
  have hu : e ≤ᶠ[atTop] (fun i : ℕ => Real.rpow (B * s^(i+1)) (1 / (i+1 : ℝ))) := by
    filter_upwards [hh] with i hi
    exact Real.rpow_le_rpow (norm_nonneg _) hi.2 (by positivity)
  rw [he]
  constructor
  · exact h₁.limsup_eq.ge.trans (limsup_le_limsup hl
      h₁.isBoundedUnder_ge.isCoboundedUnder_le (h₂.isBoundedUnder_le.mono_le hu))
  · have hc : IsCoboundedUnder (· ≤ ·) atTop e :=
      isCoboundedUnder_le_of_le _ (fun i => Real.rpow_nonneg (norm_nonneg (x i-p)) (1/(i+1:ℝ)))
    exact (limsup_le_limsup hu hc h₂.isBoundedUnder_le).trans h₂.limsup_eq.le

/-- If the error is comparable to a positive scalar sequence, a uniform
one-step lower bound and two-step contraction imply R-linear convergence
and exclude R-superlinear convergence. -/
theorem linear_of_two_step {x : ℕ → E} {p : E} {a : ℕ → ℝ} {r q K : ℝ} {N : ℕ}
    (h0 : 0 < a 0) (hK : 0 < K) (hr : 0 < r) (hq : 0 < q) (hlt : q < 1)
    (hx : ∀ i, a i ≤ ‖x (N+i) - p‖ ∧ ‖x (N+i) - p‖ ≤ K*a i)
    (hl : ∀ i, r*a i ≤ a (i+1)) (hu : ∀ i, a (i+2) ≤ q*a i) :
    rLinearConvergenceTo x p ∧ ¬ rSuperlinearConvergenceTo x p ∧
      r ≤ rRate 1 x p ∧ rRate 1 x p ≤ (1+q)/2 := by
  let s := (1+q)/2
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := by unfold s; linarith
  have hq' : q ≤ s^2 := by unfold s; nlinarith [sq_nonneg (1-q)]
  let B := max (a 0) (a 1 / s)
  have hB := h0.trans_le (show a 0 ≤ B from le_max_left _ _)
  have hlo (i : ℕ) : a 0 * r^i ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ r]
      exact (mul_le_mul_of_nonneg_left ih hr.le).trans (hl i)
  have hup (i : ℕ) : a i ≤ B*s^i ∧ a (i+1) ≤ B*s^(i+1) := by
    induction i with
    | zero =>
      simpa using And.intro (show a 0 ≤ B from le_max_left _ _)
        ((div_le_iff₀ hs).mp (show a 1 / s ≤ B from le_max_right _ _))
    | succ i ih =>
      refine ⟨ih.2, (hu i).trans ?_⟩
      rw [show i.succ+1 = i+2 by omega, pow_add, ← mul_assoc, mul_comm _ (s^2)]
      exact (mul_le_mul_of_nonneg_left ih.1 hq.le).trans
        (mul_le_mul_of_nonneg_right hq' (by positivity))
  obtain ⟨ht, h₁, h₂⟩ := bounds_of_geometric (x := x) (p := p) (N := N)
    h0 (mul_pos hK hB) hr hs hs' (fun i => ⟨(hlo i).trans (hx i).1,
      (hx i).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hup i).1 hK.le)⟩)
  exact ⟨⟨ht, hr.trans_le h₁, h₂.trans_lt hs'⟩,
    fun h => (hr.trans_le h₁).ne' h.2, h₁, h₂⟩

end RRate
