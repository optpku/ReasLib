module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

@[expose] public section

universe u

namespace Set

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The barrier cone of a set `C` in a real inner product space is the effective domain of
its primal support function. It consists of directions `u` for which the extended-real
supremum of `inner ℝ x u` over `x ∈ C` is strictly below positive infinity. -/
noncomputable def innerBarrierCone (C : Set 𝓗) : Set 𝓗 :=
  effective_domain (SupportFunction.support_function_primal C)

/-- A direction belongs to the barrier cone of `C` exactly when the primal support value
of `C` in that direction is strictly below positive infinity. -/
theorem mem_innerBarrierCone_iff {C : Set 𝓗} {u : 𝓗} :
    u ∈ innerBarrierCone C ↔ SupportFunction.support_function_primal C u < ⊤ := by
  rfl

end Set
