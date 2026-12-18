/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Deferred.Tree
import Mathlib.Tactic.NormNum

/-!
# Four challenges per coordinate, with a deferred last reply
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

namespace Four

open Shape

def ll : Shape := ⟨1, 6.777, 1.84, 31.272, 0.098⟩
def lr : Shape := ⟨4.193, 3.692, 3.544, 32.941, 0⟩
def rl : Shape := ⟨2.152, 6.247, 2.56, 31.292, 0⟩
def rr : Shape := ⟨3.047, 5.094, 2.886, 32.382, 0⟩
def left : Shape := ⟨1, 4.193, 4.864, 51.765, 37.805⟩
def right : Shape := ⟨2.152, 3.047, 4.998, 46.521, 43.138⟩
def half : Shape := ⟨1, 2.152, 28.516, 150.937, 118.175⟩
def origin : Shape := ⟨1, 1, 155.852, 425, 425⟩

private theorem ll_can : ll.Can 1 := by
  apply Shape.terminal (u := 17.807) (d := -12.465) (t := -0.902)
    (u' := 3.789) (d' := 10.468) (t' := 14.276)
  all_goals norm_num [Good, Wing, Shape.swap, ll]

private theorem lr_can : lr.Can 1 := by
  apply Shape.terminal (u := 15.669) (d := -13.079) (t := -4.193)
    (u' := 9.387) (d' := 13.079) (t' := 23.646)
  all_goals norm_num [Good, Wing, Shape.swap, lr]

private theorem rl_can : rl.Can 1 := by
  apply Shape.terminal (u := 13.491) (d := -15.649) (t := -2.152)
    (u' := 6.403) (d' := 12.65) (t' := 19.068)
  all_goals norm_num [Good, Wing, Shape.swap, rl]

private theorem rr_can : rr.Can 1 := by
  apply Shape.terminal (u := 14.639) (d := -14.696) (t := -3.047)
    (u' := 8.028) (d' := 13.122) (t' := 21.161)
  all_goals norm_num [Good, Wing, Shape.swap, rr]

private theorem left_can : left.Can 2 := by
  refine Shape.node (q := ll) (p := lr) ?_ ?_ ?_ ?_ ?_ ll_can lr_can
  all_goals norm_num [Good, Next, Shape.swap, left, ll, lr]

private theorem right_can : right.Can 2 := by
  refine Shape.node (q := rl) (p := rr) ?_ ?_ ?_ ?_ ?_ rl_can rr_can
  all_goals norm_num [Good, Next, Shape.swap, right, rl, rr]

private theorem half_can : half.Can 3 := by
  refine Shape.node (q := left) (p := right) ?_ ?_ ?_ ?_ ?_ left_can right_can
  all_goals norm_num [Good, Next, Shape.swap, half, left, right]

theorem origin_can : origin.Can 4 := by
  refine Shape.node (q := half) (p := half) ?_ ?_ ?_ ?_ ?_ half_can half_can
  all_goals norm_num [Good, Next, Shape.swap, origin, half]

end Four

end ValueAdversary.Deferred
