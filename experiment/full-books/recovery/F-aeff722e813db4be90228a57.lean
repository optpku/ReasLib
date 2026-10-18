import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aeff722e813db4be90228a57






-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [ProperSpace E]

/- Theorem 6.4 is `source-facing` for the Chapter 6 proximal-operator existence theory. Domain
sampling shows that the relevant owner abstractions for this statement already live upstream:

- `IsCoerciveExtendedRealFunction` and `attains_min_on_closed_set_of_coercive` from Chapter 2,
- `proximal_objective` and the set-valued proximal map `prox[f]` from Definition 6.1.

Accordingly, this file should only state the existence theorem for `prox[f] x`; it should not
duplicate local owners for coercivity, minimizer existence, or proximal-set membership. -/

-- Proof sketch: the quadratic penalty `u ↦ (1 / 2) ‖u - x‖²` is continuous, hence closed after
-- coercing to `EReal`. Adding it to the closed function `f` yields a closed proximal objective.
omit [ProperSpace E] in
/-  If `f` is lower semicontinuous, then its proximal objective at `x` is lower semicontinuous. -/

theorem recovered_0
    {f : E → EReal} (hf_closed : LowerSemicontinuous f) (x : E) :
    LowerSemicontinuous (proximal_objective f x) := by
  first
  | exact _root_.lowerSemicontinuous_proximal_objective
  | exact _root_.lowerSemicontinuous_proximal_objective (f := f) (hf_closed := hf_closed) (x := x)
  | solve | apply _root_.lowerSemicontinuous_proximal_objective <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (hf_closed : LowerSemicontinuous f) (x : E)
    (hcoercive : IsCoerciveExtendedRealFunction (proximal_objective f x)) :
    (prox[f] x).Nonempty := by
  first
  | exact _root_.prox_nonempty_of_closed_and_proximal_objective_coercive
  | exact _root_.prox_nonempty_of_closed_and_proximal_objective_coercive (f := f) (hf_closed := hf_closed) (x := x) (hcoercive := hcoercive)
  | solve | apply _root_.prox_nonempty_of_closed_and_proximal_objective_coercive <;> assumption

#print axioms recovered_1
end



end Recovery_F_aeff722e813db4be90228a57
