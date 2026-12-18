/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic gap identities for two consecutive steps
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Consecutive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

/-- A nonnegative objective gap with exact quadratic expansion about
every point. No positive definiteness is assumed. -/
structure Form (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  z : E
  val : E → ℝ
  grad : E → E
  zero : val z = 0
  nn : ∀ x, 0 ≤ val x
  expand : ∀ x y, val y = val x + ⟪grad x,y-x⟫ + val (z + (y-x))
  hom : ∀ (c : ℝ) x, val (z + c • x) = c^2 * val (z+x)

namespace Form

variable (F : Form E)

def cost (d : E) := F.val (F.z+d)

theorem cost_nn (d : E) : 0 ≤ F.cost d := F.nn _

theorem cost_at (x : E) : F.cost (x-F.z) = F.val x := by simp [cost]

theorem flip (x y : E) : F.cost (x-y) = F.cost (y-x) := by
  simpa only [cost,neg_one_smul,neg_sub,neg_sq,one_pow,one_mul] using F.hom (-1) (y-x)

theorem pair (x y : E) :
    ⟪F.grad y,y-x⟫ = F.val y - F.val x + F.cost (y-x) := by
  rw [← neg_sub x y,inner_neg_right,neg_sub,← F.flip x y]
  unfold cost
  linarith only [F.expand y x]

theorem center (y : E) : ⟪F.grad y,y-F.z⟫ = 2*F.val y := by
  rw [F.pair,F.cost_at,F.zero]
  ring

theorem paired (u y d : E) :
    ⟪F.grad u,d⟫ ≤ ⟪F.grad y,d⟫ + F.cost (u-y) + F.cost d := by
  have h := F.expand y (y+d)
  have h' := F.expand u (y+d)
  rw [add_sub_cancel_left] at h
  rw [show y+d-u = y-u+d by abel,inner_add_right] at h'
  rw [F.flip u y]
  unfold cost
  linarith only [h,h',F.expand u y,F.nn (F.z+(y-u+d))]

/-- Absorb the negative contribution of the previous objective value
in the two-step potential. -/
theorem absorb (x y : E) : F.val x ≤ 4/3*F.val y + 4*F.cost (y-x) := by
  have h := F.expand y (y+(3:ℝ) • (y-x))
  rw [add_sub_cancel_left,real_inner_smul_right,F.hom,F.pair] at h
  unfold cost at *
  linarith only [h,F.nn (y+(3:ℝ) • (y-x))]

/-- The first regularization step uses half the gradient factor of
the steps that follow. -/
theorem initial {o x : E} (h : F.grad x = (‖o-x‖/2) • (o-x)) :
    F.val x ≤ (1/27)*‖o-F.z‖^3 := by
  have he := F.center x
  rw [h,show x-F.z = o-F.z-(o-x) by abel,real_inner_smul_left,
    inner_sub_right,real_inner_self_eq_norm_sq] at he
  have hu := mul_le_mul_of_nonneg_left (real_inner_le_norm (o-x) (o-F.z)) (norm_nonneg (o-x))
  have hn : 0 ≤ (‖o-x‖ - 2/3*‖o-F.z‖)^2 * (‖o-x‖ + 1/3*‖o-F.z‖) := by positivity
  linarith only [he,hu,hn]

end Form

end AcceleratedCubic.Consecutive
