import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.AlternatingMinimizationCompositeModel
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_02f06031f8773f12e960f7b6





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, NormedSpace ℝ (Ei i)]

/-  The standing composite-model assumptions for Algorithm 14.3: each block term `g_i` is proper,
closed, convex, and continuous on its effective domain; the smooth term `f` never takes the value
`-∞`, is closed with convex effective domain, is differentiable on
`interior (effective_domain f)`, and the effective domain of the block-separable regularizer
`separableSum g` lies in `interior (effective_domain f)`. -/

namespace IsAlternatingMinimizationCompositeModel

variable {f : ((i : Fin p) → Ei i) → EReal}
variable {g : (i : Fin p) → Ei i → EReal}

/-  The blockwise properness assumptions and the domain-compatibility clause force
`effective_domain f` to be nonempty. -/

theorem recovered_1
    (h : IsAlternatingMinimizationCompositeModel f g) :
    (effective_domain f).Nonempty := by
  first
  | exact _root_.IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty
  | exact _root_.IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty (h := h)
  | solve | apply _root_.IsAlternatingMinimizationCompositeModel.f_effective_domain_nonempty <;> assumption

#print axioms IsAlternatingMinimizationCompositeModel.recovered_1

theorem recovered_2
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.IsAlternatingMinimizationCompositeModel.f_proper
  | exact _root_.IsAlternatingMinimizationCompositeModel.f_proper (h := h)
  | solve | apply _root_.IsAlternatingMinimizationCompositeModel.f_proper <;> assumption

#print axioms IsAlternatingMinimizationCompositeModel.recovered_2

instance recovered_3
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f :=
  h.f_proper


example : @IsAlternatingMinimizationCompositeModel.recovered_3 = @_root_.IsAlternatingMinimizationCompositeModel.instIsProperExtendedRealFunction := rfl
#print axioms IsAlternatingMinimizationCompositeModel.recovered_3
end IsAlternatingMinimizationCompositeModel

end



end Recovery_F_02f06031f8773f12e960f7b6
