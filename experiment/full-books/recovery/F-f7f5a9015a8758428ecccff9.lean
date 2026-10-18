import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_38
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f7f5a9015a8758428ecccff9





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Assumption 8.38 is `source-facing`: the textbook fixes a finite family of component objectives
for the incremental projected subgradient method and requires one common subgradient bound on the
feasible set `C`. The canonical owners already present in the project are
`IsProperExtendedRealFunction`, `LowerSemicontinuous`, `is_convex_function`, and
`strongDualSubdifferential`, so the public API packages exactly that componentwise convex-analysis
data together with the chosen common bound constant. -/

/-  Assumption 8.38: a finite family of component functions `f i`, indexed by `i = 1, …, m`,
admits a common constant `L > 0` such that (a) each `f i` is proper, closed, and convex, and (b)
every continuous-dual subgradient of every `f i` at every point of `C` has norm at most `L`. -/


instance recovered_1 {m : ℕ} {f : Fin m → E → EReal} {C : Set E} :
    CoeOut (IncrementalProjectedSubgradientAssumptions f C) ℝ where
  coe h := h.L


#print axioms recovered_1
example {m : ℕ} {f : Fin m → E → EReal} {C : Set E} (h : IncrementalProjectedSubgradientAssumptions f C) :
    (h : ℝ) = IncrementalProjectedSubgradientAssumptions.bound h := rfl
end



end Recovery_F_f7f5a9015a8758428ecccff9
