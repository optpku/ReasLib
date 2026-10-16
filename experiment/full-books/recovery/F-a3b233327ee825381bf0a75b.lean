import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a3b233327ee825381bf0a75b




-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Filter Metric
open scoped Topology

variable {E : Type u}

/-  A proper extended-real-valued function never takes the value `-∞` and has nonempty effective
domain. -/

section

variable [NormedAddCommGroup E]

/-  Definition 2.5: a proper extended-real-valued function is coercive when its values tend to
`∞` along the filter `‖x‖ → ∞`. -/

section

variable [ProperSpace E] {f : E → EReal}

-- Proof sketch: use the coercive field `hf.tendsto_top`, rewrite `comap norm atTop` as
-- `cobounded E` via `comap_norm_atTop`, then identify `cobounded E` with `cocompact E` on a
-- proper space.
/-  On a proper normed group, a coercive extended-real-valued function tends to `∞` along the
cocompact filter. -/

theorem IsCoerciveExtendedRealFunction.recovered_2
    (hf : IsCoerciveExtendedRealFunction f) : Tendsto f (cocompact E) (𝓝 (⊤ : EReal)) := by
  first
  | exact _root_.IsCoerciveExtendedRealFunction.tendsto_top_cocompact
  | exact _root_.IsCoerciveExtendedRealFunction.tendsto_top_cocompact (hf := hf)
  | solve | apply _root_.IsCoerciveExtendedRealFunction.tendsto_top_cocompact <;> assumption

#print axioms IsCoerciveExtendedRealFunction.recovered_2

instance recovered_3 [hf : IsCoerciveExtendedRealFunction f] :
    Fact (Tendsto f (cocompact E) (𝓝 (⊤ : EReal))) where
  out := hf.tendsto_top_cocompact


example : @recovered_3 = @_root_.instFactTendstoTopCocompact := rfl
#print axioms recovered_3
end

end



end Recovery_F_a3b233327ee825381bf0a75b
