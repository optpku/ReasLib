import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d11fbe6838bd350bc6f0516e



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Assumption 8.12 is `source-facing`: the textbook assumes one uniform constant controlling the
norms of all subgradients on the feasible set `C`. Domain sampling against Chapter 3 shows that
the canonical owner for norm-bounded subgradients is the continuous-dual bridge
`strongDualSubdifferential f x`, not a separate wrapper around chosen Euclidean selections. The
public API therefore packages one chosen bound together with its positivity and the pointwise norm
estimate on that owner set. -/

/-  Assumption 8.12: a subgradient norm bound on `f` over `C` consists of a constant `L_f > 0`
such that every continuous-dual subgradient of `f` at every point of `C` has norm at most
`L_f`. -/


instance recovered_1 {f : E → EReal} {C : Set E} : CoeOut (SubgradientNormBoundOn f C) ℝ where
  coe h := h.L_f


#print axioms recovered_1
example {f : E → EReal} {C : Set E} (h : SubgradientNormBoundOn f C) :
    (h : ℝ) = SubgradientNormBoundOn.bound h := rfl
end



end Recovery_F_d11fbe6838bd350bc6f0516e
