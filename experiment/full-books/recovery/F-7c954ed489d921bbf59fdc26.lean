import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_36
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c954ed489d921bbf59fdc26



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open scoped BigOperators

section

variable {m : ℕ} {p : ℝ}
variable {E : Fin m → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

/- Definition 1.36: the composite `l_p` norm on a finite Cartesian product of normed vector
spaces is the canonical `PiLp` construction, i.e. the `L^p` norm on the `WithLp` copy of the
finite product. -/
recall PiLp.norm_eq_sum

-- Proof sketch: apply `PiLp.norm_eq_sum` to the element `WithLp.toLp (ENNReal.ofReal p) u`, then
-- simplify the exponent `((ENNReal.ofReal p).toReal)` to `p` using `ENNReal.toReal_ofReal` under
-- the hypothesis `1 ≤ p`.
/-  The canonical `PiLp` norm on a finite family of normed spaces is the textbook composite `l_p`
norm formula. -/

theorem recovered_0 (hp : 1 ≤ p) (u : ∀ i : Fin m, E i) :
    ‖WithLp.toLp (ENNReal.ofReal p) u‖ = (∑ i, ‖u i‖ ^ p) ^ (1 / p) := by
  first
  | exact _root_.WithLp.norm_toLp_eq_sum_component_norm_rpow
  | solve | apply _root_.WithLp.norm_toLp_eq_sum_component_norm_rpow <;> assumption

#print axioms recovered_0
end



end Recovery_F_7c954ed489d921bbf59fdc26
