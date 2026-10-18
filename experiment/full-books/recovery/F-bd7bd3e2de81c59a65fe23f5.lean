import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bd7bd3e2de81c59a65fe23f5






-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Source-facing note: this item fixes the standing assumptions for the composite mirror-descent
problem `min_x (f x + g x)`. The canonical owners already present in the project are
`IsProperExtendedRealFunction`, `LowerSemicontinuous`, `is_convex_function`,
`SubgradientNormBoundOn`, mathlib's minimizer predicate `IsMinOn`, and `IsGLB`. The source item
includes both the optimizer/value data and the bounded-subgradient constant `L_f`, but later
Chapter 9 statements do not always use the bound. To avoid baking the `L_f` package into
unrelated theorem surfaces, the public API separates the core composite convex minimization owner
from the stronger source-facing mirror-descent problem owner. -/

/-  The core composite-convex minimization assumptions for `min_x (f x + g x)`: `f` and `g` are
proper, closed, and convex, `dom(g) ⊆ interior(dom(f))`, and `XStar = X^*` is the nonempty
optimal set with optimal value `FOpt = F_opt`. -/



instance recovered_2
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ}
    [h : IsCompositeConvexMinimizationProblem f g XStar FOpt] :
    Fact (XStar.Nonempty ∧ IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal)) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩

/-  A composite mirror-descent problem canonically induces the Chapter 8 bounded-subgradient
owner on `effective_domain g`. -/

example : @recovered_2 = @_root_.instFactCompositeOptimalSetNonemptyAndOptimalValueIsGLB := rfl
#print axioms recovered_2

def IsCompositeMirrorDescentProblem.recovered_3
    {f g : E → EReal} {XStar : Set E} {FOpt Lf : ℝ}
    (h : IsCompositeMirrorDescentProblem f g XStar FOpt Lf) :
    SubgradientNormBoundOn f (effective_domain g) :=
  { L_f := Lf
    L_f_pos := h.Lf_pos
    norm_le := h.subgradient_norm_le }

/-  A composite mirror-descent problem canonically packages nonemptiness of the optimal set, the
greatest-lower-bound characterization of the optimal value, and positivity of `L_f`. -/

example : @IsCompositeMirrorDescentProblem.recovered_3 = @_root_.IsCompositeMirrorDescentProblem.subgradientNormBoundOn := rfl
#print axioms IsCompositeMirrorDescentProblem.recovered_3

instance recovered_4
    {f g : E → EReal} {XStar : Set E} {FOpt Lf : ℝ}
    [h : IsCompositeMirrorDescentProblem f g XStar FOpt Lf] :
    Fact (XStar.Nonempty ∧ IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal) ∧ 0 < Lf) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB, h.Lf_pos⟩


example : @recovered_4 = @_root_.instFactCompositeOptimalSetNonemptyOptimalValueIsGLBAndLfPos := rfl
#print axioms recovered_4
end



end Recovery_F_bd7bd3e2de81c59a65fe23f5
