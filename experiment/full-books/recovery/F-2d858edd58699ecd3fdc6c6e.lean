import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_26
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2d858edd58699ecd3fdc6c6e



-- Declarations for this item will be appended below by the statement pipeline.

open scoped Interval

section

/- Lemma 8.26 is `source-facing`: it compares the integral of a nonincreasing real function on
adjacent unit intervals with the sum of its values at consecutive integers. The canonical owners
are `ContinuousOn`, `AntitoneOn`, interval integrals, and the integer interval `Finset.Icc`. -/

-- Proof sketch: on each unit interval `[k, k + 1]` with `k ∈ {a, …, b}`, antitonicity gives
-- `f (k + 1) ≤ f t ≤ f k`. Integrating over that interval and summing the resulting inequalities
-- yields the lower and upper bounds by the left- and right-shifted interval integrals.
/-  Lemma 8.26: if `f : [a - 1, b + 1] → ℝ` is continuous and nonincreasing on the real interval
with integer endpoints `a - 1` and `b + 1`, then the sum of its values at the integers
`a, a + 1, …, b` lies between the integrals over `[a, b + 1]` and `[a - 1, b]`. -/

theorem recovered_0
    (f : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (h_cont : ContinuousOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ))))
    (h_anti : AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ)))) :
    ((∫ t in (a : ℝ)..(((b + 1 : ℤ) : ℝ)), f t) ≤
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ))) ∧
      (Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) ≤
        ∫ t in (((a - 1 : ℤ) : ℝ))..(b : ℝ), f t) := by
  first
  | exact _root_.sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn
  | solve | apply _root_.sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn <;> assumption

#print axioms recovered_0
end



end Recovery_F_2d858edd58699ecd3fdc6c6e
