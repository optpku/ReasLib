import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_310ccd98320e1e1bfa5eb7b2





universe u

namespace Function

section

variable {E : Type u}

/-  The canonical extended-real-valued lift of a real-valued potential. -/

abbrev recovered_0 (ω : E → ℝ) : E → EReal :=
  Real.toEReal ∘ ω

/-  Evaluating the canonical extended-real-valued lift of a real-valued potential. -/

example : @Function.recovered_0 = @_root_.Function.toEReal := rfl
#print axioms Function.recovered_0

@[simp] theorem recovered_1 (ω : E → ℝ) (x : E) :
    ω.toEReal x = ω x := by
  first
  | exact _root_.Function.toEReal_apply
  | exact _root_.Function.toEReal_apply (ω := ω) (x := x)
  | solve | apply _root_.Function.toEReal_apply <;> assumption

#print axioms Function.recovered_1
end

section

variable {E : Type u} [Nonempty E]

/-  A real-valued function, viewed in `EReal`, is proper. -/

theorem recovered_2 (ω : E → ℝ) :
    IsProperExtendedRealFunction ω.toEReal := by
  first
  | exact _root_.Function.toEReal_isProper
  | exact _root_.Function.toEReal_isProper (ω := ω)
  | solve | apply _root_.Function.toEReal_isProper <;> assumption

#print axioms Function.recovered_2
end

section

variable {E : Type u} [TopologicalSpace E]

/-  Continuity of a real-valued function implies lower semicontinuity of its canonical
`EReal` coercion. -/

theorem recovered_3
    {ω : E → ℝ} (hω : Continuous ω) :
    LowerSemicontinuous ω.toEReal := by
  first
  | exact _root_.Function.toEReal_lowerSemicontinuous_of_continuous
  | exact _root_.Function.toEReal_lowerSemicontinuous_of_continuous (ω := ω) (hω := hω)
  | solve | apply _root_.Function.toEReal_lowerSemicontinuous_of_continuous <;> assumption

#print axioms Function.recovered_3
end

section

variable {E : Type u} [PseudoMetricSpace E]

/-  A Lipschitz real-valued function remains lower semicontinuous after coercion to `EReal`. -/

theorem recovered_4
    {ω : E → ℝ} {L : NNReal} (hω : LipschitzWith L ω) :
    LowerSemicontinuous ω.toEReal := by
  first
  | exact _root_.Function.toEReal_lowerSemicontinuous_of_lipschitz
  | exact _root_.Function.toEReal_lowerSemicontinuous_of_lipschitz (ω := ω) (L := L) (hω := hω)
  | solve | apply _root_.Function.toEReal_lowerSemicontinuous_of_lipschitz <;> assumption

#print axioms Function.recovered_4
end

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-  A convex real-valued function remains convex after coercion to `EReal`. -/

theorem recovered_5
    {ω : E → ℝ} (hω : ConvexOn ℝ Set.univ ω) :
    is_convex_function ω.toEReal := by
  first
  | exact _root_.Function.toEReal_isConvexFunction
  | exact _root_.Function.toEReal_isConvexFunction (ω := ω) (hω := hω)
  | solve | apply _root_.Function.toEReal_isConvexFunction <;> assumption

#print axioms Function.recovered_5
end

end Function



end Recovery_F_310ccd98320e1e1bfa5eb7b2
