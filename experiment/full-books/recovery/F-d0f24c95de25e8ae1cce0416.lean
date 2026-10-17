import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_21
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d0f24c95de25e8ae1cce0416




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/- Definition 10.21 is `source-facing`: the primitive data are the smoothness constant `L_f` and
the positive strong-convexity modulus `σ`. The chapter owner for their ratio is the condition
number itself; notation and elementary positivity facts are derived API. When `L_f` is itself
positive, Chapter 6 already provides the canonical bridge `Lf.toNNReal : NNReal`, so downstream
files should reuse `κ(Lf.toNNReal, σ)` rather than rebuilding that bridge through
`Real.toNNReal (Lf : ℝ)`. -/

/-  Definition 10.21: the condition number attached to the smoothness constant `L_f` and the
positive strong-convexity modulus `σ` is the ratio `L_f / σ`. -/

def recovered_0 (Lf : NNReal) (σ : PosReal) : ℝ :=
  (Lf : ℝ) / (σ : ℝ)


example : @recovered_0 = @_root_.condition_number := rfl
#print axioms recovered_0

-- Proof sketch: this is just the defining formula of `condition_number`.
/-  Expanding `condition_number` yields the ratio `L_f / σ`. -/

@[simp] theorem recovered_1 (Lf : NNReal) (σ : PosReal) :
    κ(Lf, σ) = (Lf : ℝ) / (σ : ℝ) := by
  first
  | exact _root_.condition_number_eq
  | exact _root_.condition_number_eq (Lf := Lf) (σ := σ)
  | solve | apply _root_.condition_number_eq <;> assumption

#print axioms recovered_1

theorem recovered_2 (Lf : NNReal) (σ : PosReal) :
    0 ≤ κ(Lf, σ) := by
  first
  | exact _root_.condition_number_nonneg
  | exact _root_.condition_number_nonneg (Lf := Lf) (σ := σ)
  | solve | apply _root_.condition_number_nonneg <;> assumption

#print axioms recovered_2
end



end Recovery_F_d0f24c95de25e8ae1cce0416
