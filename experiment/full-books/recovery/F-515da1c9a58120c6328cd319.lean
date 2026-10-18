import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_47
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_515da1c9a58120c6328cd319







-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-  The penalty `x ↦ λ ‖x‖_α` built from the auxiliary seminorm `alpha`. -/

def recovered_0 (alpha : Seminorm ℝ E) (lam : ℝ) : E → EReal :=
  fun x ↦ ((lam * alpha x : ℝ) : EReal)

-- Proof sketch: unfold `alphaNormPenalty`; the displayed scalar multiple of `alpha x` is exactly
-- its definition.
/-  Evaluating `alphaNormPenalty alpha λ` at `x` gives the scalar value `λ ‖x‖_α`. -/

example : @recovered_0 = @_root_.alphaNormPenalty := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (alpha : Seminorm ℝ E) (lam : ℝ) (x : E) :
    alphaNormPenalty alpha lam x = ((lam * alpha x : ℝ) : EReal) := by
  first
  | exact _root_.alphaNormPenalty_apply
  | exact _root_.alphaNormPenalty_apply (alpha := alpha) (lam := lam) (x := x)
  | solve | apply _root_.alphaNormPenalty_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Example 6.47 is `source-facing`: the proximal objective still uses the ambient Euclidean
structure on `E`, but the penalty is built from a second norm `‖·‖_α` on the same real vector
space. The canonical owner API already present in the project is the set-valued proximal mapping
`prox[...]`, the set-valued projection mapping `P[...]`, the support function `support_function`,
and mathlib's canonical seminorm ball API. The primitive data are the auxiliary seminorm
`alpha : Seminorm ℝ E`; the dual ball is a derived `bridge/view` set built from the support
function of the seminorm unit ball, and the projection side should stay on the chapter owner
`P[...]` rather than on a local chosen-projection wrapper. -/

/-  The closed dual unit ball `{y ∈ E | ‖y‖_{α,*} ≤ 1}` under the ambient Riesz identification
`y ↦ toDualMap ℝ E y`, defined through the support function of the canonical seminorm unit ball
`alpha.closedBall 0 1`. -/

def recovered_2 (alpha : Seminorm ℝ E) : Set E :=
  {y | support_function (alpha.closedBall 0 1) (toDualMap ℝ E y) ≤ 1}

-- Proof sketch: unfold `alphaDualUnitBall`; membership is definitionally the inequality
-- `support_function (alpha.closedBall 0 1) (toDualMap y) ≤ 1`.
/-  A point belongs to `alphaDualUnitBall alpha` exactly when its Riesz functional has auxiliary
dual norm at most `1`. -/

example : @recovered_2 = @_root_.alphaDualUnitBall := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (alpha : Seminorm ℝ E) (y : E) :
    y ∈ alphaDualUnitBall alpha ↔
      support_function (alpha.closedBall 0 1) (toDualMap ℝ E y) ≤ 1 := by
  first
  | exact _root_.mem_alphaDualUnitBall_iff
  | exact _root_.mem_alphaDualUnitBall_iff (alpha := alpha) (y := y)
  | solve | apply _root_.mem_alphaDualUnitBall_iff <;> assumption

#print axioms recovered_3

theorem recovered_4
    (alpha : Seminorm ℝ E) (y : E) :
    y ∈ alphaDualUnitBall alpha ↔ ∀ z, (toDualMap ℝ E y) z ≤ alpha z := by
  first
  | exact _root_.mem_alphaDualUnitBall_iff_le_seminorm
  | exact _root_.mem_alphaDualUnitBall_iff_le_seminorm (alpha := alpha) (y := y)
  | solve | apply _root_.mem_alphaDualUnitBall_iff_le_seminorm <;> assumption

#print axioms recovered_4

theorem recovered_5 (alpha : Seminorm ℝ E) :
    (alphaDualUnitBall alpha).Nonempty := by
  first
  | exact _root_.alphaDualUnitBall_nonempty
  | exact _root_.alphaDualUnitBall_nonempty (alpha := alpha)
  | solve | apply _root_.alphaDualUnitBall_nonempty <;> assumption

#print axioms recovered_5

theorem recovered_6 (alpha : Seminorm ℝ E) :
    IsClosed (alphaDualUnitBall alpha) := by
  first
  | exact _root_.alphaDualUnitBall_isClosed
  | exact _root_.alphaDualUnitBall_isClosed (alpha := alpha)
  | solve | apply _root_.alphaDualUnitBall_isClosed <;> assumption

#print axioms recovered_6

theorem recovered_7 (alpha : Seminorm ℝ E) :
    Convex ℝ (alphaDualUnitBall alpha) := by
  first
  | exact _root_.alphaDualUnitBall_convex
  | exact _root_.alphaDualUnitBall_convex (alpha := alpha)
  | solve | apply _root_.alphaDualUnitBall_convex <;> assumption

#print axioms recovered_7
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Proof sketch: this is the dual-ball support-function identity from the earlier chapter,
-- specialized to the auxiliary norm `alpha` and transported back to `E` through `toDualMap ℝ E`.
/-  The support function of the auxiliary dual unit ball recovers the auxiliary norm
`‖·‖_α`. -/

theorem recovered_8
    (alpha : Seminorm ℝ E) (x : E) :
    support_function (alphaDualUnitBall alpha) (toDualMap ℝ E x) = ((alpha x : ℝ) : EReal) := by
  first
  | exact _root_.support_function_alphaDualUnitBall_eq_alpha
  | exact _root_.support_function_alphaDualUnitBall_eq_alpha (alpha := alpha) (x := x)
  | solve | apply _root_.support_function_alphaDualUnitBall_eq_alpha <;> assumption

#print axioms recovered_8
variable (alpha : Seminorm ℝ E)

-- Proof sketch: evaluate both sides pointwise, rewrite the support function of the dual unit ball
-- using `support_function_alphaDualUnitBall_eq_alpha`, and identify the remaining scalar product.
/-  Helper for Example 6.47: the auxiliary penalty is the scalar multiple of the support function of
its auxiliary dual unit ball. -/

theorem recovered_9
    (lam : ℝ) :
    alphaNormPenalty alpha lam = (((lam : ℝ) : EReal) • σ[alphaDualUnitBall alpha]) := by
  first
  | exact _root_.alphaNormPenalty_eq_smul_support_function_primal_alphaDualUnitBall
  | exact _root_.alphaNormPenalty_eq_smul_support_function_primal_alphaDualUnitBall (lam := lam)
  | solve | apply _root_.alphaNormPenalty_eq_smul_support_function_primal_alphaDualUnitBall <;> assumption

#print axioms recovered_9

theorem recovered_10
    (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[alphaNormPenalty alpha lam] x =
      Set.image (fun u : E ↦ x - lam • u) (P[alphaDualUnitBall alpha] (lam⁻¹ • x)) := by
  first
  | exact _root_.prox_alphaNormPenalty_eq_sub_smul_projection_mapping_alphaDualUnitBall
  | exact _root_.prox_alphaNormPenalty_eq_sub_smul_projection_mapping_alphaDualUnitBall (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_alphaNormPenalty_eq_sub_smul_projection_mapping_alphaDualUnitBall <;> assumption

#print axioms recovered_10
end


end


end Recovery_F_515da1c9a58120c6328cd319
