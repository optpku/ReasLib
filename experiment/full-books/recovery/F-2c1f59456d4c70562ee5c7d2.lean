import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Definition_14_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2c1f59456d4c70562ee5c7d2




-- Declarations for this item will be appended below by the statement pipeline.

section

/- Definition 14.3 is `source-facing`: the textbook item first gives Powell's explicit
three-variable formula. For the coordinate-section minimizer sets, the relevant Chapter 14 owner
abstraction is the fixed-base block argmin set `alternating_minimization_argmin` from Lemma 14.1.
Accordingly, the primitive data here are just the curried scalar formula together with its thin
`bridge/view` to the Chapter 14 block-objective API on `Fin 3 → ℝ`; the `x`, `y`, and `z`
section argmin sets are derived API and should be stated through that owner rather than as
separate local set definitions. -/

/-  Definition 14.3: Powell's example objective for the failure of alternating minimization,
defined by
`φ(x, y, z) = -xy - yz - zx + [x - 1]_+^2 + [-x - 1]_+^2 + [y - 1]_+^2 + [-y - 1]_+^2 +
[z - 1]_+^2 + [-z - 1]_+^2`. -/

def recovered_0 (x y z : ℝ) : ℝ :=
  -(x * y) - y * z - z * x +
    (x - 1)⁺ ^ 2 + (-x - 1)⁺ ^ 2 +
    (y - 1)⁺ ^ 2 + (-y - 1)⁺ ^ 2 +
    (z - 1)⁺ ^ 2 + (-z - 1)⁺ ^ 2


example : @recovered_0 = @_root_.powell_example_objective := rfl
#print axioms recovered_0
local notation "φ" => powell_example_objective

/-  The Chapter 14 block-objective view of Powell's example, obtained by regarding the displayed
three-variable formula as an extended-real function on `Fin 3 → ℝ`. This is the canonical bridge
to `alternating_minimization_argmin`. -/

def recovered_1 (u : Fin 3 → ℝ) : EReal :=
  (φ (u 0) (u 1) (u 2) : EReal)

/-  Evaluating `powell_example` on the block vector `![x, y, z]` recovers the original
three-variable objective, viewed in `EReal`. -/

example : @recovered_1 = @_root_.powell_example := rfl
#print axioms recovered_1

@[simp] theorem recovered_2 (x y z : ℝ) :
    powell_example ![x, y, z] = (φ x y z : EReal) := by
  first
  | exact _root_.powell_example_apply
  | exact _root_.powell_example_apply (x := x) (y := y) (z := z)
  | solve | apply _root_.powell_example_apply <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3 (x y z : ℝ) :
    φ x y z =
      -(x * y) - y * z - z * x +
        (x - 1)⁺ ^ 2 + (-x - 1)⁺ ^ 2 +
        (y - 1)⁺ ^ 2 + (-y - 1)⁺ ^ 2 +
        (z - 1)⁺ ^ 2 + (-z - 1)⁺ ^ 2 := by
  first
  | exact _root_.powell_example_objective_apply
  | exact _root_.powell_example_objective_apply (x := x) (y := y) (z := z)
  | solve | apply _root_.powell_example_objective_apply <;> assumption

#print axioms recovered_3

theorem recovered_4 (x y z : ℝ) :
    φ x y z = φ y z x := by
  first
  | exact _root_.powell_example_objective_cyclic
  | exact _root_.powell_example_objective_cyclic (x := x) (y := y) (z := z)
  | solve | apply _root_.powell_example_objective_cyclic <;> assumption

#print axioms recovered_4

def recovered_5 (a x : ℝ) : ℝ :=
  -a * x + (x - 1)⁺ ^ 2 + (-x - 1)⁺ ^ 2

/-  Helper for Definition 14.3: on the left region `x ≤ -1`, only the `[-x - 1]_+^2` penalty is
active. -/

example : @recovered_5 = @_root_.powell_scalar_slice := rfl
#print axioms recovered_5

lemma recovered_6 {a x : ℝ} (hx : x ≤ -1) :
    powell_scalar_slice a x = -a * x + (x + 1) ^ 2 := by
  first
  | exact _root_.powell_scalar_slice_of_le_neg_one
  | exact _root_.powell_scalar_slice_of_le_neg_one (a := a) (x := x) (hx := hx)
  | solve | apply _root_.powell_scalar_slice_of_le_neg_one <;> assumption

#print axioms recovered_6

lemma recovered_7 {a x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    powell_scalar_slice a x = -a * x := by
  first
  | exact _root_.powell_scalar_slice_of_mem_Icc
  | exact _root_.powell_scalar_slice_of_mem_Icc (a := a) (x := x) (hx := hx)
  | solve | apply _root_.powell_scalar_slice_of_mem_Icc <;> assumption

#print axioms recovered_7

lemma recovered_8 {a x : ℝ} (hx : 1 ≤ x) :
    powell_scalar_slice a x = -a * x + (x - 1) ^ 2 := by
  first
  | exact _root_.powell_scalar_slice_of_one_le
  | exact _root_.powell_scalar_slice_of_one_le (a := a) (x := x) (hx := hx)
  | solve | apply _root_.powell_scalar_slice_of_one_le <;> assumption

#print axioms recovered_8

lemma recovered_9 {a : ℝ} (ha : 0 < a) :
    powell_scalar_slice a (1 + a / 2) = -a - a ^ 2 / 4 := by
  first
  | exact _root_.powell_scalar_slice_pos_candidate
  | exact _root_.powell_scalar_slice_pos_candidate (a := a) (ha := ha)
  | solve | apply _root_.powell_scalar_slice_pos_candidate <;> assumption

#print axioms recovered_9

lemma recovered_10 {a : ℝ} (ha : a < 0) :
    powell_scalar_slice a (-1 + a / 2) = a - a ^ 2 / 4 := by
  first
  | exact _root_.powell_scalar_slice_neg_candidate
  | exact _root_.powell_scalar_slice_neg_candidate (a := a) (ha := ha)
  | solve | apply _root_.powell_scalar_slice_neg_candidate <;> assumption

#print axioms recovered_10

lemma recovered_11 {α : Type*} (f : α → ℝ) (c : ℝ) (x : α) :
    IsMinOn (fun t ↦ ((f t + c : ℝ) : EReal)) Set.univ x ↔
      IsMinOn (fun t ↦ ((f t : ℝ) : EReal)) Set.univ x := by
  first
  | exact _root_.isMinOn_univ_ereal_add_const_iff
  | exact _root_.isMinOn_univ_ereal_add_const_iff (α := α) (f := f) (c := c) (x := x)
  | solve | apply _root_.isMinOn_univ_ereal_add_const_iff <;> assumption

#print axioms recovered_11

lemma recovered_12 (t y z : ℝ) :
    powell_example (Function.update ![0, y, z] 0 t) =
      ((powell_scalar_slice (y + z) t +
        (-y * z + (y - 1)⁺ ^ 2 + (-y - 1)⁺ ^ 2 + (z - 1)⁺ ^ 2 + (-z - 1)⁺ ^ 2) : ℝ) : EReal) := by
  first
  | exact _root_.powell_example_update_zero_apply
  | exact _root_.powell_example_update_zero_apply (t := t) (y := y) (z := z)
  | solve | apply _root_.powell_example_update_zero_apply <;> assumption

#print axioms recovered_12

lemma recovered_13 {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    IsMinOn (fun t ↦ ((powell_scalar_slice 0 t : ℝ) : EReal)) Set.univ x := by
  first
  | exact _root_.powell_scalar_slice_zero_isMinOn
  | exact _root_.powell_scalar_slice_zero_isMinOn (x := x) (hx := hx)
  | solve | apply _root_.powell_scalar_slice_zero_isMinOn <;> assumption

#print axioms recovered_13

lemma recovered_14 {x : ℝ} :
    IsMinOn (fun t ↦ ((powell_scalar_slice 0 t : ℝ) : EReal)) Set.univ x ↔
      x ∈ Set.Icc (-1 : ℝ) 1 := by
  first
  | exact _root_.powell_scalar_slice_isMinOn_zero_iff
  | exact _root_.powell_scalar_slice_isMinOn_zero_iff (x := x)
  | solve | apply _root_.powell_scalar_slice_isMinOn_zero_iff <;> assumption

#print axioms recovered_14

lemma recovered_15 {a : ℝ} (ha : 0 < a) :
    IsMinOn (fun t ↦ ((powell_scalar_slice a t : ℝ) : EReal)) Set.univ (1 + a / 2) := by
  first
  | exact _root_.powell_scalar_slice_pos_isMinOn
  | exact _root_.powell_scalar_slice_pos_isMinOn (a := a) (ha := ha)
  | solve | apply _root_.powell_scalar_slice_pos_isMinOn <;> assumption

#print axioms recovered_15

lemma recovered_16 {a x : ℝ} (ha : 0 < a) :
    IsMinOn (fun t ↦ ((powell_scalar_slice a t : ℝ) : EReal)) Set.univ x ↔
      x = 1 + a / 2 := by
  first
  | exact _root_.powell_scalar_slice_isMinOn_pos_iff
  | exact _root_.powell_scalar_slice_isMinOn_pos_iff (a := a) (x := x) (ha := ha)
  | solve | apply _root_.powell_scalar_slice_isMinOn_pos_iff <;> assumption

#print axioms recovered_16

lemma recovered_17 {a : ℝ} (ha : a < 0) :
    IsMinOn (fun t ↦ ((powell_scalar_slice a t : ℝ) : EReal)) Set.univ (-1 + a / 2) := by
  first
  | exact _root_.powell_scalar_slice_neg_isMinOn
  | exact _root_.powell_scalar_slice_neg_isMinOn (a := a) (ha := ha)
  | solve | apply _root_.powell_scalar_slice_neg_isMinOn <;> assumption

#print axioms recovered_17

lemma recovered_18 {a x : ℝ} (ha : a < 0) :
    IsMinOn (fun t ↦ ((powell_scalar_slice a t : ℝ) : EReal)) Set.univ x ↔
      x = -1 + a / 2 := by
  first
  | exact _root_.powell_scalar_slice_isMinOn_neg_iff
  | exact _root_.powell_scalar_slice_isMinOn_neg_iff (a := a) (x := x) (ha := ha)
  | solve | apply _root_.powell_scalar_slice_isMinOn_neg_iff <;> assumption

#print axioms recovered_18

theorem recovered_19 (a : ℝ) :
    {x : ℝ | IsMinOn (fun t ↦ ((powell_scalar_slice a t : ℝ) : EReal)) Set.univ x} =
      if a = 0 then Set.Icc (-1 : ℝ) 1 else {a.sign * (1 + |a| / 2)} := by
  first
  | exact _root_.powell_scalar_slice_argmin_eq
  | exact _root_.powell_scalar_slice_argmin_eq (a := a)
  | solve | apply _root_.powell_scalar_slice_argmin_eq <;> assumption

#print axioms recovered_19

theorem recovered_20 (y z : ℝ) :
    alternating_minimization_argmin powell_example ![0, y, z] 0 =
      if y + z = 0 then Set.Icc (-1 : ℝ) 1 else {(y + z).sign * (1 + |y + z| / 2)} := by
  first
  | exact _root_.powell_example_x_argmin_eq
  | exact _root_.powell_example_x_argmin_eq (y := y) (z := z)
  | solve | apply _root_.powell_example_x_argmin_eq <;> assumption

#print axioms recovered_20

theorem recovered_21 (x z : ℝ) :
    alternating_minimization_argmin powell_example ![x, 0, z] 1 =
      if x + z = 0 then Set.Icc (-1 : ℝ) 1 else {(x + z).sign * (1 + |x + z| / 2)} := by
  first
  | exact _root_.powell_example_y_argmin_eq
  | exact _root_.powell_example_y_argmin_eq (x := x) (z := z)
  | solve | apply _root_.powell_example_y_argmin_eq <;> assumption

#print axioms recovered_21

theorem recovered_22 (x y : ℝ) :
    alternating_minimization_argmin powell_example ![x, y, 0] 2 =
      if x + y = 0 then Set.Icc (-1 : ℝ) 1 else {(x + y).sign * (1 + |x + y| / 2)} := by
  first
  | exact _root_.powell_example_z_argmin_eq
  | exact _root_.powell_example_z_argmin_eq (x := x) (y := y)
  | solve | apply _root_.powell_example_z_argmin_eq <;> assumption

#print axioms recovered_22
end



end Recovery_F_2c1f59456d4c70562ee5c7d2
