import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1ddf97f332aad0533800a386




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

/- Definition 10.11 lies in the Chapter 10 stepsize-rule domain.

Domain sampling against the nearby project API identifies:
- `PosReal` from Definition 6.7 as the canonical owner for positive scalar parameters;
- `Function.const` as the canonical owner for a constant sequence;
- `uses_proximal_gradient_Lf_stepsize_rule` from Remark 10.19 as a neighboring source-facing
  constant-rule owner, showing that the primitive mathematical data are the admissible parameter
  while the schedule itself is derived from the constant-map abstraction.

Triage:
- `source-facing`: the admissible parameter `barL ∈ (L_f / 2, ∞)`;
- `core/canonical`: the constant map `Function.const`;
- `bridge/view`: using an admissible parameter as the constant value of that map.

Primitive data are therefore only the admissible parameter. The constant strategy should be
recalled through the canonical constant-map owner rather than by maintaining a second exact-copy
local definition. -/

/-  An admissible constant parameter for the nonconvex proximal-gradient constant stepsize
strategy is a positive value `barL` satisfying `L_f / 2 < barL`. -/

abbrev recovered_0 (Lf : NNReal) :=
  { barL : PosReal // (Lf : ℝ) / 2 < (barL : ℝ) }


example : @recovered_0 = @_root_.ProximalGradientConstantStepsizeParameter := rfl
#print axioms recovered_0
namespace ProximalGradientConstantStepsizeParameter


theorem recovered_1 {Lf : NNReal} (barL : ProximalGradientConstantStepsizeParameter Lf) :
    (Lf : ℝ) / 2 < (barL : ℝ) := by
  first
  | exact _root_.ProximalGradientConstantStepsizeParameter.lower_bound
  | exact _root_.ProximalGradientConstantStepsizeParameter.lower_bound (Lf := Lf) (barL := barL)
  | solve | apply _root_.ProximalGradientConstantStepsizeParameter.lower_bound <;> assumption

#print axioms ProximalGradientConstantStepsizeParameter.recovered_1
end ProximalGradientConstantStepsizeParameter

variable {Lf : NNReal}

/- Definition 10.11: for an admissible parameter `barL ∈ (L_f / 2, ∞)`, the constant stepsize
strategy is the canonical constant map on `ℕ` with value `barL`. -/
#check (Function.const ℕ : PosReal → ℕ → PosReal)

end


end


end Recovery_F_1ddf97f332aad0533800a386
