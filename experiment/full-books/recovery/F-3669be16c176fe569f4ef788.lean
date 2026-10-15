import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3669be16c176fe569f4ef788




-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u

/-  The scalar `{0, 1}`-valued indicator of the nonzero locus, expressed via the canonical set
indicator. -/

noncomputable def recovered_0 (y : ℝ) : ℝ :=
  ({0} : Set ℝ)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y

/-  `l0Indicator` is the canonical set indicator of the complement of `{0}` with constant value
`1`. -/

example : @recovered_0 = @_root_.l0Indicator := rfl
#print axioms recovered_0

theorem recovered_1 :
    l0Indicator = (({0} : Set ℝ)ᶜ.indicator fun _ ↦ (1 : ℝ)) := by
  first
  | exact _root_.l0Indicator_eq_indicator_compl
  | solve | apply _root_.l0Indicator_eq_indicator_compl <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 :
    l0Indicator 0 = 0 := by
  first
  | exact _root_.l0Indicator_zero
  | solve | apply _root_.l0Indicator_zero <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3 {y : ℝ} (hy : y ≠ 0) :
    l0Indicator y = 1 := by
  first
  | exact _root_.l0Indicator_of_ne_zero
  | solve | apply _root_.l0Indicator_of_ne_zero <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 {y : ℝ} :
    l0Indicator y = 0 ↔ y = 0 := by
  first
  | exact _root_.l0Indicator_eq_zero_iff
  | solve | apply _root_.l0Indicator_eq_zero_iff <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 {y : ℝ} :
    l0Indicator y = 1 ↔ y ≠ 0 := by
  first
  | exact _root_.l0Indicator_eq_one_iff
  | solve | apply _root_.l0Indicator_eq_one_iff <;> assumption

#print axioms recovered_5
section

-- Proof sketch: unfold `l0Indicator`; if `a < 0`, neither branch can satisfy
-- `l0Indicator y ≤ a`, since both possible values `0` and `1` are nonnegative.
/-  The sublevel set of `l0Indicator` is empty below `0`. -/

theorem recovered_6 {a : ℝ} (ha : a < 0) :
    l0Indicator ⁻¹' Set.Iic a = ∅ := by
  first
  | exact _root_.l0Indicator_sublevelSet_of_lt_zero
  | solve | apply _root_.l0Indicator_sublevelSet_of_lt_zero <;> assumption

#print axioms recovered_6

theorem recovered_7 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    l0Indicator ⁻¹' Set.Iic a = ({0} : Set ℝ) := by
  first
  | exact _root_.l0Indicator_sublevelSet_of_nonneg_of_lt_one
  | solve | apply _root_.l0Indicator_sublevelSet_of_nonneg_of_lt_one <;> assumption

#print axioms recovered_7

theorem recovered_8 {a : ℝ} (ha : 1 ≤ a) :
    l0Indicator ⁻¹' Set.Iic a = Set.univ := by
  first
  | exact _root_.l0Indicator_sublevelSet_of_one_le
  | solve | apply _root_.l0Indicator_sublevelSet_of_one_le <;> assumption

#print axioms recovered_8

theorem recovered_9 (a : ℝ) :
    IsClosed (l0Indicator ⁻¹' Set.Iic a) := by
  first
  | exact _root_.l0Indicator_isClosed_preimage_Iic
  | solve | apply _root_.l0Indicator_isClosed_preimage_Iic <;> assumption

#print axioms recovered_9

theorem recovered_10 :
    LowerSemicontinuous l0Indicator := by
  first
  | exact _root_.l0Indicator_lowerSemicontinuous
  | solve | apply _root_.l0Indicator_lowerSemicontinuous <;> assumption

#print axioms recovered_10
section

variable {ι : Type u} [Fintype ι]

-- Proof sketch: `hammingNorm x` is the canonical owner object for the number of nonzero
-- coordinates of `x`, while each term `l0Indicator (x i)` contributes `1` exactly when `x i ≠ 0`
-- and `0` otherwise; compare the resulting finite sum with `(hammingNorm x : ℝ)`.
/-  The `ℓ₀` count is the finite sum of the scalar nonzero indicators of the coordinates. -/

theorem recovered_11 (x : ι → ℝ) :
    (hammingNorm x : ℝ) = ∑ i, l0Indicator (x i) := by
  first
  | exact _root_.hammingNorm_eq_sum_l0Indicator
  | solve | apply _root_.hammingNorm_eq_sum_l0Indicator <;> assumption

#print axioms recovered_11

theorem recovered_12 :
    LowerSemicontinuous (fun x : ι → ℝ ↦ (hammingNorm x : ℝ)) := by
  first
  | exact _root_.hammingNorm_lowerSemicontinuous
  | solve | apply _root_.hammingNorm_lowerSemicontinuous <;> assumption

#print axioms recovered_12
end

end



end Recovery_F_3669be16c176fe569f4ef788
