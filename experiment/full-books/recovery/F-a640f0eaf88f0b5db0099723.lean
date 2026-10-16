import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_0_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a640f0eaf88f0b5db0099723



-- Declarations for this item will be appended below by the statement pipeline.

/- Proposition 12.0.2 is a `bridge/view` item: the source-facing series starts at `n = 1`,
while the core owner abstraction is the mathlib `p`-series theorem
`Real.summable_one_div_nat_pow`, stated on `n : ℕ` starting at `0`. The proposition is the
canonical shift-by-one specialization of that owner. -/
recall summable_nat_add_iff
recall Real.summable_one_div_nat_pow

/-  Proposition 12.0.2: the series `∑_{n=1}^{\infty} 1 / n^2` converges. -/

theorem recovered_0 :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
  first
  | exact _root_.one_div_nat_sq_summable_from_one
  | solve | apply _root_.one_div_nat_sq_summable_from_one <;> assumption

#print axioms recovered_0



end Recovery_F_a640f0eaf88f0b5db0099723
