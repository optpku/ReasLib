import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_41f2e704a5b3428e823ea9e1



-- Declarations for this item will be appended below by the statement pipeline.

namespace Function

section

variable {ι : Type*}

/- Definition 7.3 is `source-facing`: the textbook property is invariance under coordinatewise
absolute value on `ℝ^n`, here expressed on the canonical owner space `ι → ℝ` and specializing to
`ℝ^n` when `ι = Fin n`. The primitive data are just that invariance identity. The canonical
bridge/view toward the nonnegative cone is the coordinatewise map
`nnabs : (ι → ℝ) → (ι → ℝ≥0)`, and factorization through that map is derived API rather than
primitive data. -/

/-  The coordinatewise map from `ι → ℝ` to `ι → ℝ≥0` obtained by taking absolute values. When
`ι = Fin n`, this is the usual map from `ℝ^n` to the nonnegative orthant. -/

def recovered_0 (x : ι → ℝ) : ι → NNReal :=
  Real.nnabs ∘ x

/-  Definition 7.3: an extended-real-valued function on `ι → ℝ` is absolutely symmetric when it
depends only on the coordinatewise absolute values of its input, equivalently when `f x = f (|x|)`
for every `x`. For `ι = Fin n`, this is the textbook notion on `ℝⁿ`. -/

example : @Function.recovered_0 = @_root_.Function.nnabs := rfl
#print axioms Function.recovered_0
abbrev nnabs := @Function.recovered_0

def recovered_1 (f : (ι → ℝ) → EReal) : Prop :=
  ∀ x, f x = f (|x|)


example : @Function.recovered_1 = @_root_.Function.IsAbsolutelySymmetric := rfl
#print axioms Function.recovered_1
abbrev IsAbsolutelySymmetric := @Function.recovered_1

@[simp] theorem recovered_2 (x : ι → ℝ) (i : ι) :
    nnabs x i = Real.nnabs (x i) := by
  first
  | exact _root_.Function.nnabs_apply
  | solve | apply _root_.Function.nnabs_apply <;> assumption

#print axioms Function.recovered_2

@[simp] theorem recovered_3 (x : ι → ℝ) : (fun i ↦ ((nnabs x i : NNReal) : ℝ)) = |x| := by
  first
  | exact _root_.Function.coe_nnabs
  | solve | apply _root_.Function.coe_nnabs <;> assumption

#print axioms Function.recovered_3

@[simp] theorem recovered_4 (x : ι → ℝ) : nnabs (|x|) = nnabs x := by
  first
  | exact _root_.Function.nnabs_abs
  | solve | apply _root_.Function.nnabs_abs <;> assumption

#print axioms Function.recovered_4

theorem recovered_5 (f : (ι → ℝ) → EReal) :
    IsAbsolutelySymmetric f ↔ ∃ g : (ι → NNReal) → EReal, f = g ∘ nnabs := by
  first
  | exact _root_.Function.isAbsolutelySymmetric_iff_exists_factor_through_nnabs
  | solve | apply _root_.Function.isAbsolutelySymmetric_iff_exists_factor_through_nnabs <;> assumption

#print axioms Function.recovered_5
end

end Function



end Recovery_F_41f2e704a5b3428e823ea9e1
