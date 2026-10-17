import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9f664b2d0d69150202819c4b

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

open Metric
open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Proposition 5.3 is `source-facing`: its mathematical content is the differentiability of
`x ↦ (infDist x C)^2 / 2` for a nonempty closed convex set together with the explicit gradient
formula `x - P_C(x)`. Domain sampling identifies Proposition 3.12's
`hasGradientAt_half_sq_infDist` as the owner abstraction for that content, Theorem 5.4's firm
nonexpansiveness of `metricProjection` as the key Lipschitz input, and Definition 5.1's
`is_l_smooth_on` as a derived Chapter 5 bridge. The primitive data are only the set `C` and its
nonempty/closed/convex hypotheses; the gradient field is derived from the owner theorem rather
than stored through a parallel local wrapper. -/
recall hasGradientAt_half_sq_infDist

section

variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)

local notation "P" => fun x ↦
  (metricProjection C hC_nonempty hC_closed hC_convex x : E)

-- Proof sketch: write the gradient difference as `(x - y) - (P x - P y)`, expand its squared
-- norm, and use firm nonexpansiveness of the metric projection to bound the cross term.
/-  Proposition 5.3 companion: for a nonempty closed convex set, the explicit gradient field
`x ↦ x - P_C(x)` is nonexpansive. -/

theorem recovered_0 (x y : E) :
    ‖(x - P x) - (y - P y)‖ ≤ ‖x - y‖ := by
  first
  | exact _root_.half_sq_infDist_sub_metricProjection_nonexpansive
  | exact _root_.half_sq_infDist_sub_metricProjection_nonexpansive (x := x) (y := y)
  | solve | apply _root_.half_sq_infDist_sub_metricProjection_nonexpansive <;> assumption

#print axioms recovered_0
end

-- Proof sketch: Proposition 3.12 gives differentiability everywhere and identifies the gradient as
-- `x - P_C(x)`. For the owner-level smoothness statement, it remains to show this gradient field is
-- `1`-Lipschitz. Writing the gradient difference as `(x - y) - (P_C(x) - P_C(y))`, expanding its
-- squared norm, and applying firm nonexpansiveness of the metric projection yields the estimate.
variable [FiniteDimensional ℝ E]


private theorem recovered_1
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) :
    is_l_smooth_on (fun z ↦ (infDist z C) ^ 2 / 2) Set.univ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_3.0.half_sq_infDist_is_l_smooth_of_nonempty_closed")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_3.0.half_sq_infDist_is_l_smooth_of_nonempty_closed") (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_3.0.half_sq_infDist_is_l_smooth_of_nonempty_closed") <;> assumption

#print axioms recovered_1

theorem recovered_2 (C : Set E) (hC_convex : Convex ℝ C) :
    is_l_smooth_on (fun z ↦ (infDist z C) ^ 2 / 2) Set.univ 1 := by
  first
  | exact _root_.half_sq_infDist_is_l_smooth
  | exact _root_.half_sq_infDist_is_l_smooth (C := C) (hC_convex := hC_convex)
  | solve | apply _root_.half_sq_infDist_is_l_smooth <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_9f664b2d0d69150202819c4b
