import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_525057d7f10e2fcefcddea36



-- Declarations for this item will be appended below by the statement pipeline.

universe u

variable {E : Type u} [TopologicalSpace E]

section

-- Proof sketch: if `a ≠ ⊤` and `f x ≤ a`, then automatically `f x < ⊤`, so every `Iic a`
-- sublevel set lies in the effective domain.
omit [TopologicalSpace E] in
/-  Any `Iic a` sublevel set with `a ≠ ⊤` is contained in the effective domain. -/

theorem recovered_0 {f : E → EReal} {a : EReal} (ha : a ≠ ⊤) :
    f ⁻¹' Set.Iic a ⊆ effective_domain f := by
  first
  | exact _root_.preimage_Iic_subset_effective_domain
  | exact _root_.preimage_Iic_subset_effective_domain (f := f) (a := a) (ha := ha)
  | solve | apply _root_.preimage_Iic_subset_effective_domain <;> assumption

#print axioms recovered_0

theorem recovered_1 (f : E → EReal)
    (h_cont : ContinuousOn f (effective_domain f))
    (h_closed : IsClosed (effective_domain f)) :
    LowerSemicontinuous f := by
  first
  | exact _root_.lowerSemicontinuous_of_continuousOn_effective_domain
  | exact _root_.lowerSemicontinuous_of_continuousOn_effective_domain (f := f) (h_cont := h_cont) (h_closed := h_closed)
  | solve | apply _root_.lowerSemicontinuous_of_continuousOn_effective_domain <;> assumption

#print axioms recovered_1
end



end Recovery_F_525057d7f10e2fcefcddea36
