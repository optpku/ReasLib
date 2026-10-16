import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ebbf995738332f2269f8ebed



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 5.2 is a `bridge/view` item in the chapter smoothness API: the owner predicate
`is_l_smooth_on` is already defined in Definition 5.1, and this file only records the textbook
`C^{1,1}` notation by specializing that owner predicate to the whole space. -/

/-  The notation `C^{1,1}` is represented by the existence of some global smoothness parameter
`L ≥ 0`. -/

def recovered_0 (f : E → ℝ) : Prop :=
  ∃ L : NNReal, is_l_smooth_on f Set.univ L


example : @recovered_0 = @_root_.is_c11 := rfl
#print axioms recovered_0
end


end


end Recovery_F_ebbf995738332f2269f8ebed
