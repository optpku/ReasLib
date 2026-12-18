/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.Turn
public import ReasLib.Optimization.Algorithms.AcceleratedCubic.LineWeights
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic acceleration on objectives with a common cone of supporting gradients
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Turn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {o v w : E} {L X : ℝ} {j : ℕ}

open CubicGrowth
open RadialStep (weight loss)

/-- The updates at indices two and three need no angle check. -/
theorem after_start (hL : 0 ≤ L) (hj : 2 ≤ j)
    (ha : 4 ≤ j → Allowed o v w)
    (h : ∀ z, X ≤ L * (remainderAt o w z - remainderAt o v z + weight j * ‖z-v‖^3)) :
    X ≤ 0 := by
  obtain ⟨hl,hu⟩ := Line.weight_bounds j
  by_cases hx : 4 ≤ j
  · exact decrease hL hl hu (ha hx) h
  have hs := (RadialStep.checked j hj (by omega)).bound hL hl h
  have ha' : loss j = 0 ∧ loss (j+1) = 0 := by
    rcases show j=2 ∨ j=3 by omega with rfl|rfl <;> norm_num [loss]
  simpa only [ha'.1,ha'.2,zero_mul,sub_zero,mul_zero] using hs

open scoped RealInnerProductSpace

/-- Directions along which the objective is bounded above on a ray
have nonpositive pairing with every supporting gradient. -/
theorem dot_of_ray {f : E → ℝ} {g z p x : E} {b : ℝ}
    (hf : ∀ y, f x + ⟪g,y-x⟫ ≤ f y)
    (h : ∀ t : ℝ, 0 ≤ t → f (z+t • p) ≤ b) :
    ⟪g,p⟫ ≤ 0 := by
  by_contra! ht
  let t := (|b-f x-⟪g,z-x⟫|+1) / ⟪g,p⟫
  have hh := (hf (z+t • p)).trans (h t (by unfold t; positivity))
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right] at hh
  have he : t * ⟪g,p⟫ = |b-f x-⟪g,z-x⟫|+1 := div_mul_cancel₀ _ ht.ne'
  linarith only [he,hh,le_abs_self (b-f x-⟪g,z-x⟫)]

/-- Bounded upper values on one ray per basis direction imply
pairwise nonnegative inner products between supporting gradients.
The starting points of the rays can differ. -/
theorem acute_of_rays {ι : Type*} [Fintype ι] {f : E → ℝ}
    (e : OrthonormalBasis ι ℝ E) (h : ∀ i, ∃ z : E, ∃ b : ℝ,
      ∀ t : ℝ, 0 ≤ t → f (z+t • e i) ≤ b) {x y u v : E}
    (hx : ∀ p, f x + ⟪u,p-x⟫ ≤ f p) (hy : ∀ p, f y + ⟪v,p-y⟫ ≤ f p) :
    0 ≤ ⟪u,v⟫ := by
  rw [← e.sum_inner_mul_inner u v]
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨z,b,hb⟩ := h i
  rw [real_inner_comm v (e i)]
  exact mul_nonneg_of_nonpos_of_nonpos (dot_of_ray hx hb) (dot_of_ray hy hb)

/-- Positive combinations of fixed directions with pairwise nonnegative
inner products also give a sufficient condition, with no independence
or orthogonality assumption on the directions. -/
theorem acute_of_sum {ι : Type*} [Fintype ι] {u v : E}
    (a : ι → E) (ha : ∀ i j, 0 ≤ ⟪a i,a j⟫)
    {b c : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hu : u = ∑ i, b i • a i) (hv : v = ∑ i, c i • a i) :
    0 ≤ ⟪u,v⟫ := by
  rw [hu,hv,sum_inner]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [real_inner_smul_left,inner_sum]
  refine mul_nonneg (hb i) (Finset.sum_nonneg fun j _ => ?_)
  rw [real_inner_smul_right]
  exact mul_nonneg (hc j) (ha i j)

end AcceleratedCubic.Turn
