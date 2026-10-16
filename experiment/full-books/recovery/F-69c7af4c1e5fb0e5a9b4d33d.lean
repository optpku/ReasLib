import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_69c7af4c1e5fb0e5a9b4d33d



-- Declarations for this item will be appended below by the statement pipeline.

section

variable {α : Type*} [AddGroup α] [LinearOrder α]

/- Definition 6.4 is `source-facing`: domain sampling against Chapter 6's generic scalar
`soft_thresholding` owner in `Definition_6_2`, its coordinatewise lift in `Definition_6_3`, and
mathlib's generic absolute-value API shows that the primitive data here is only an ordered additive
group with `0`, `|·|`, and singleton sets. The owner abstraction is therefore the thresholding map
itself at that generic ordered layer, while the three branch formulas remain derived API. -/

/-  Definition 6.4: the hard-thresholding operator with threshold `a` sends `s` to `{0}` when
`|s| < a`, to `{s}` when `a < |s|`, and to `{0, s}` on the threshold `|s| = a`. -/

def recovered_0 (a : α) : α → Set α :=
  fun s ↦
    if |s| < a then
      {0}
    else if a < |s| then
      {s}
    else
      {0, s}


example : @recovered_0 = @_root_.hard_thresholding := rfl
#print axioms recovered_0
end


section

variable {α : Type*} [AddGroup α] [LinearOrder α]

-- Proof sketch: evaluating `𝓗[a]` at `s` is exactly the defining three-branch formula.
/-  Evaluating the hard-thresholding operator gives its defining three-branch set-valued formula. -/

@[simp] theorem recovered_1 (a s : α) :
    𝓗[a] s = if |s| < a then {0} else if a < |s| then {s} else {0, s} := by
  first
  | exact _root_.hard_thresholding_apply
  | solve | apply _root_.hard_thresholding_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 {a s : α} (h : |s| < a) :
    𝓗[a] s = {0} := by
  first
  | exact _root_.hard_thresholding_of_abs_lt
  | solve | apply _root_.hard_thresholding_of_abs_lt <;> assumption

#print axioms recovered_2

theorem recovered_3 {a s : α} (h : a < |s|) :
    𝓗[a] s = {s} := by
  first
  | exact _root_.hard_thresholding_of_lt_abs
  | solve | apply _root_.hard_thresholding_of_lt_abs <;> assumption

#print axioms recovered_3

theorem recovered_4 {a s : α} (h : |s| = a) :
    𝓗[a] s = {0, s} := by
  first
  | exact _root_.hard_thresholding_of_abs_eq
  | solve | apply _root_.hard_thresholding_of_abs_eq <;> assumption

#print axioms recovered_4
end



end Recovery_F_69c7af4c1e5fb0e5a9b4d33d
