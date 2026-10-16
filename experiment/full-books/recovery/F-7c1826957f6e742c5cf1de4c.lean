import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_0_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c1826957f6e742c5cf1de4c




-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators
open Bornology

/- Theorem 12.0.4 is `source-facing`: the textbook object is the partial-sum sequence
`s_m = ∑_{n=1}^m 1 / n^2`. Domain sampling shows that the owner abstraction is the chapter's
summability theorem `one_div_nat_sq_summable_from_one`, together with mathlib's canonical
derived API `Summable.hasSum`, `HasSum.tendsto_sum_nat`, and
`CauchySeq.isBounded_range`. The primitive data are only the summable sequence
`n ↦ 1 / ((n + 1 : ℕ) : ℝ)^2`; boundedness of its partial sums is derived API. -/

/-  Theorem 12.0.4: the sequence `s_m = ∑_{n=1}^m 1 / n^2` is bounded. -/

theorem recovered_0 :
    IsBounded
      (Set.range (fun m : ℕ ↦ ∑ n ∈ Finset.range m, 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
  first
  | exact _root_.one_div_nat_sq_partialSums_isBounded
  | solve | apply _root_.one_div_nat_sq_partialSums_isBounded <;> assumption

#print axioms recovered_0



end Recovery_F_7c1826957f6e742c5cf1de4c
