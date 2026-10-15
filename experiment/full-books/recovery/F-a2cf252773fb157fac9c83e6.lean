import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Corollary_2_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a2cf252773fb157fac9c83e6



-- Declarations for this item will be appended below by the statement pipeline.

universe u

variable {E : Type u} [TopologicalSpace E]

-- Proof sketch: compose `hf` with the continuous coercion `ℝ → EReal`, then apply
-- `Continuous.lowerSemicontinuous` to the resulting `EReal`-valued function.
/-  Corollary 2.1: a continuous real-valued function is closed, i.e. lower semicontinuous after
viewing it as an `EReal`-valued function. -/

theorem recovered_0 {f : E → ℝ} (hf : Continuous f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  first
  | exact _root_.continuous_real_isClosed
  | solve | apply _root_.continuous_real_isClosed <;> assumption

#print axioms recovered_0



end Recovery_F_a2cf252773fb157fac9c83e6
