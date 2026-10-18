import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b78707d8841facb695349c64




noncomputable section

open WithLp (toLp)
open scoped Pointwise

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/- Example 6.9 is `source-facing`: it computes the proximal map of the finite-product
logarithmic barrier. Domain sampling points to the existing owner abstractions
the Chapter 4 owner `negative_log_barrier`, the finite-product owner `separableSum` from
Theorem 6.6, and the singleton bridge
`prox_separableSum_eq_singleton_iff_coordinatewise` from Remark 6.7. The refined file therefore
keeps only the vector formula on the canonical finite-index owner surface `EuclideanSpace ℝ ι`,
whose specialization to `ι = Fin n` is the textbook `ℝ^n`, and reuses those owners directly
instead of duplicating a scalar barrier wrapper. -/

-- Proof sketch: apply the singleton bridge for separable proximal operators from Remark 6.7 to
-- the constant family given by the positive-ray scaling of `negative_log_barrier`. The no-`⊥`
-- side condition follows because `negative_log_barrier` never takes the value `⊥`, and positive
-- scalar multiplication preserves `⊤`. The coordinatewise singleton
-- formula is exactly Lemma 6.5 specialized with `0 < lam`.
/-  Example 6.9: for `λ > 0`, the proximal mapping of the coordinatewise logarithmic barrier on a
finite positive orthant is the singleton vector whose `j`-th coordinate is
`(x_j + √(x_j^2 + 4 λ)) / 2`. For `ι = Fin n`, this is the textbook formula on `ℝ^n`. -/

theorem recovered_0 {lam : ℝ} (hlam : 0 < lam)
    (x : E) :
    prox[PiLp.separableSum (fun _ ↦ (lam : EReal) • negative_log_barrier)] x =
      {toLp 2 (fun j ↦ (x j + Real.sqrt (x j ^ 2 + 4 * lam)) / 2)} := by
  first
  | exact _root_.prox_log_barrier_penalty_eq_singleton
  | exact _root_.prox_log_barrier_penalty_eq_singleton (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_log_barrier_penalty_eq_singleton <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_b78707d8841facb695349c64
