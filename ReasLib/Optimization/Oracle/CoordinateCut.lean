/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate cuts with a decreasing upper envelope

A cut uses one coordinate, fixing the reply at a point while leaving a
smaller interval on which the new objective is zero. The upper envelope
bounds every future cut at every point, including earlier queries.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary

/-- At depth `j` keep a fraction `(1-a j)/2` of the interval.
The compatibility condition ensures that even the next envelope lies
below the current one. -/
structure Plan where
  a : ℕ → ℝ
  lo : ∀ j, 0 ≤ a j
  hi : ∀ j, a j ≤ 1
  compatible : ∀ j, 1 + a j + (1 - a j) * a (j+1) ≤ 4 * a j

/-- The fraction of the original slope-times-radius left after `j` cuts. -/
def Plan.weight (p : Plan) : ℕ → ℝ
  | 0 => 1
  | j+1 => p.weight j * ((1 - p.a j) / 4)

variable {p : Plan}

/-- An interval together with the slope still available for future cuts. -/
structure Window (p : Plan) where
  depth : ℕ
  center : ℝ
  radius : ℝ
  slope : ℝ
  hr : 0 ≤ radius
  hm : 0 ≤ slope

namespace Window

variable (w : Window p)

/-- The two possible affine cuts are bounded by this function. -/
def cap (t : ℝ) := w.slope * (|t - w.center| + p.a w.depth * w.radius)

/-- Choose the exposed sign at the query. -/
def signAt (x : ℝ) : ℝ := if w.center ≤ x then 1 else -1

/-- The exposed affine function at a query `x`. -/
def cut (x t : ℝ) := w.slope * (w.signAt x * (t - w.center) + p.a w.depth * w.radius)

/-- Keep the far end of the interval and halve the slope. -/
def shrink (x : ℝ) : Window p where
  depth := w.depth + 1
  center := w.center - w.signAt x * (((1 + p.a w.depth) / 2) * w.radius)
  radius := ((1 - p.a w.depth) / 2) * w.radius
  slope := w.slope / 2
  hr := mul_nonneg (div_nonneg (sub_nonneg.mpr (p.hi w.depth)) (by norm_num)) w.hr
  hm := div_nonneg w.hm (by norm_num)

theorem abs_sign (x : ℝ) : |w.signAt x| = 1 := by
  unfold signAt
  split <;> norm_num

theorem cut_le (x t : ℝ) : w.cut x t ≤ w.cap t := by
  apply mul_le_mul_of_nonneg_left _ w.hm
  apply add_le_add_left
  exact (le_abs_self _).trans (by rw [abs_mul, w.abs_sign, one_mul])

theorem cut_eq (x : ℝ) : w.cut x x = w.cap x := by
  unfold cut cap signAt
  split
  · next h => rw [abs_of_nonneg (sub_nonneg.mpr h), one_mul]
  · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), neg_one_mul]

theorem cap_lower (x : ℝ) : p.a w.depth * (w.slope * w.radius) ≤ w.cap x := by
  unfold cap
  linarith only [mul_nonneg w.hm (abs_nonneg (x - w.center))]

theorem shift (x : ℝ) : |w.center - (w.shrink x).center| = ((1 + p.a w.depth) / 2) * w.radius := by
  unfold shrink
  dsimp
  rw [sub_sub_cancel, abs_mul, w.abs_sign, one_mul,
    abs_of_nonneg (mul_nonneg (by linarith [p.lo w.depth]) w.hr)]

theorem cap_le (x t : ℝ) : (w.shrink x).cap t ≤ w.cap t := by
  have he := abs_sub_le t w.center (w.shrink x).center
  rw [w.shift] at he
  change w.slope / 2 * (|t - (w.shrink x).center| + p.a (w.depth+1) * (((1 - p.a w.depth) / 2) * w.radius)) ≤ _
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left he w.hm,
    mul_le_mul_of_nonneg_right (p.compatible w.depth) (mul_nonneg w.hm w.hr),
    mul_nonneg w.hm (abs_nonneg (t - w.center))]

theorem subset (x t : ℝ) (ht : |t - (w.shrink x).center| ≤ (w.shrink x).radius) :
    |t - w.center| ≤ w.radius := by
  have he := abs_sub_le t (w.shrink x).center w.center
  rw [abs_sub_comm (w.shrink x).center, w.shift] at he
  change _ ≤ ((1 - p.a w.depth) / 2) * w.radius at ht
  linarith only [he, ht]

theorem cut_nonpos (x t : ℝ) (ht : |t - (w.shrink x).center| ≤ (w.shrink x).radius) :
    w.cut x t ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos w.hm
  change |t - (w.center - w.signAt x * (((1 + p.a w.depth) / 2) * w.radius))| ≤ ((1 - p.a w.depth) / 2) * w.radius at ht
  rw [abs_le] at ht
  unfold signAt at *
  by_cases h : w.center ≤ x <;> simp only [h, ↓reduceIte] at ht ⊢ <;> linarith

theorem mass (x : ℝ) :
    (w.shrink x).slope * (w.shrink x).radius = (w.slope * w.radius) * ((1 - p.a w.depth) / 4) := by
  simp only [shrink]
  ring

variable {ι : Type*}

theorem convex (x : ℝ) (i : ι) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ ι => w.cut x (y i)) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b _ _ hab
  simp only [cut, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show b = 1 - a by linarith]
  exact le_of_eq (by ring)

theorem difference (x t u : ℝ) :
    |w.cut x t - w.cut x u| = w.slope * |t - u| := by
  have he : w.cut x t - w.cut x u = w.slope * (w.signAt x * (t-u)) := by
    unfold cut
    ring
  rw [he, abs_mul, abs_mul, w.abs_sign, one_mul, abs_of_nonneg w.hm]

end Window

end ValueAdversary
