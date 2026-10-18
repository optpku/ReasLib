import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d079393379dff7b82c3840ab







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open WithLp (toLp)
open scoped BigOperators
open scoped SoftThreshold

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

/- Example 6.8 is `source-facing`: the source object is the Euclidean `ℓ¹` regularizer on a
finite-dimensional Euclidean product, specializing to `ℝ^n` when `ι = Fin n`. Domain sampling
against Proposition 3.17, Definition 6.3, Lemma 6.5, and Theorem 6.6 shows that the right owner
split is:

- `source-facing`: the regularizer `x ↦ λ ‖x‖₁`,
- `core/canonical`: mathlib's `WithLp 1` norm on the finite product, together with the Chapter 6
  owners `absolute_value_penalty`, `PiLp.separableSum`, and
  `prox_separableSum_eq_singleton_iff_coordinatewise`,
- `bridge/view`: the coordinate formula `‖x‖₁ = ∑ i, |x i|`.

Accordingly, this file reuses the chapter support owner `EuclideanSpace.l1Norm` and its textbook
`EuclideanSpace.l1Norm_eq_sum_abs`. -/

-- Proof sketch: unfold `separableSum` and `absolute_value_penalty`, then identify the resulting
-- finite sum of absolute values with the `ℓ¹` norm in Euclidean coordinates.
/-  Bridge theorem: the canonical separable-sum owner for the scalar penalty `t ↦ λ |t|` is the
Euclidean `ℓ¹` regularizer `x ↦ λ ‖x‖₁` on a finite product, specializing to `ℝ^n` when
`ι = Fin n`. -/

theorem recovered_0
    (lam : ℝ) (x : E) :
    separableSum (fun _ : ι ↦ absolute_value_penalty lam) x = ((lam * ‖x‖₁ : ℝ) : EReal) := by
  first
  | exact _root_.separableSum_absolute_value_penalty_eq_l1_norm_penalty
  | exact _root_.separableSum_absolute_value_penalty_eq_l1_norm_penalty (lam := lam) (x := x)
  | solve | apply _root_.separableSum_absolute_value_penalty_eq_l1_norm_penalty <;> assumption

#print axioms recovered_0

theorem recovered_1
    {lam : ℝ} (hlam : 0 ≤ lam) (x : E) :
    prox[fun y : E ↦ ((lam * ‖y‖₁ : ℝ) : EReal)] x =
      {T_[lam] x} := by
  first
  | exact _root_.prox_euclidean_l1_eq_singleton_softThreshold
  | exact _root_.prox_euclidean_l1_eq_singleton_softThreshold (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_euclidean_l1_eq_singleton_softThreshold <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_d079393379dff7b82c3840ab
