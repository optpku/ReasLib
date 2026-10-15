import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_19
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b90014071e94f69bc0c60773



-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

section

variable {n : ℕ} {p : ℝ}

/- Definition 1.19 is organized around the canonical owner `PiLp`: for `p ≥ 1`, the textbook
`l_p` norm on `ℝ^n` is the `PiLp` norm on the `WithLp` copy of `Fin n → ℝ`, and the source-facing
coordinate formula below is the real-valued specialization of `PiLp.norm_eq_sum`. -/
recall PiLp.norm_eq_sum

-- Proof sketch: apply `PiLp.norm_eq_sum` to `WithLp.toLp (ENNReal.ofReal p) x`, then simplify the
-- coordinates using `PiLp.toLp_apply`, `Real.norm_eq_abs`, and `ENNReal.toReal_ofReal` under the
-- hypothesis `1 ≤ p`.
/-  The canonical `PiLp` norm on `Fin n → ℝ` is the textbook `l_p` coordinate formula. -/

theorem recovered_0 (hp : 1 ≤ p) (x : Fin n → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ i, |x i| ^ p) ^ (1 / p) := by
  first
  | exact _root_.WithLp.norm_toLp_eq_sum_abs_rpow
  | solve | apply _root_.WithLp.norm_toLp_eq_sum_abs_rpow <;> assumption

#print axioms recovered_0
end



end Recovery_F_b90014071e94f69bc0c60773
