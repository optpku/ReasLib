module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Real
public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
public import ReasLib.Analysis.Optimization.Coercive

@[expose] public section

universe u

open Filter Metric
open scoped Topology

variable {E : Type u}

#check (IsProperExtendedRealFunction : (E → EReal) → Prop)

section

variable [NormedAddCommGroup E]

/- Definition 2.5: a proper extended-real-valued function is coercive when its values tend to
`∞` along the filter `‖x‖ → ∞`. -/
#check (IsCoerciveExtendedRealFunction : (E → EReal) → Prop)

section

variable [ProperSpace E]

#check (IsCoerciveExtendedRealFunction.tendsto_top_cocompact :
  ∀ {f : E → EReal}, IsCoerciveExtendedRealFunction f →
    Tendsto f (cocompact E) (𝓝 (⊤ : EReal)))

#check (instFactTendstoTopCocompact :
  ∀ {f : E → EReal} [hf : IsCoerciveExtendedRealFunction f],
    Fact (Tendsto f (cocompact E) (𝓝 (⊤ : EReal))))

end

end
