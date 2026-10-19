import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_13.Comparison
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e988186eba28ae0eb5a8a4b9




noncomputable section

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                          
                                                                           

theorem recovered_0
    {n : ℕ}
    {f : E → EReal} {x : E} {v : Fin n → E} :
    x ∈
        dual_proximal_gradient_primal_x_argmax
          f
          (dual_block_duplication E n).toLinearMap
          (WithLp.toLp 2 v) ↔
      x ∈ dual_proximal_gradient_primal_x_argmax f LinearMap.id (∑ i : Fin n, v i) := by
  first
  | exact _root_.mem_dual_primal_x_argmax_duplication_iff
  | exact _root_.mem_dual_primal_x_argmax_duplication_iff (n := n) (f := f) (x := x) (v := v)
  | solve | apply _root_.mem_dual_primal_x_argmax_duplication_iff <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_e988186eba28ae0eb5a8a4b9
