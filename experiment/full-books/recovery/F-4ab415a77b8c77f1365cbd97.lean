import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_26
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4ab415a77b8c77f1365cbd97




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open Matrix
open WithLp (toLp)
open scoped BigOperators

section

variable {m n p : ℕ}
variable
  {f : (Fin n → ℝ) → EReal}
  {g : Fin m → (Fin n → ℝ) → EReal}
  {A : Matrix (Fin p) (Fin n) ℝ} {b : Fin p → ℝ}
  {xTilde : Fin n → ℝ}
  {fOpt rho1 rho2 delta : ℝ}

local notation "IneqSpace" => EuclideanSpace ℝ (Fin m)
local notation "EqSpace" => EuclideanSpace ℝ (Fin p)

/-  The explicit positive-part inequality residual associated to the `EReal` constraint vector
`g xTilde`, viewed as a real vector through `EReal.toReal`. -/

def recovered_0
    (g : Fin m → (Fin n → ℝ) → EReal) (xTilde : Fin n → ℝ) :
    Fin m → ℝ :=
  fun i : Fin m ↦ max (EReal.toReal (g i xTilde)) 0

/-  The positive-part inequality residual at `xTilde`, viewed in the Euclidean space
`EuclideanSpace ℝ (Fin m)`. -/

example : @recovered_0 = @_root_.positivePartIneqResidual := rfl
#print axioms recovered_0

abbrev recovered_1
    (g : Fin m → (Fin n → ℝ) → EReal) (xTilde : Fin n → ℝ) : IneqSpace :=
  toLp 2 (positivePartIneqResidual g xTilde)

/-  The source-facing inequality-constraint vector `g xTilde`, viewed in the Euclidean space
`EuclideanSpace ℝ (Fin m)` through `EReal.toReal`. -/

example : @recovered_1 = @_root_.positivePartIneqResidualVec := rfl
#print axioms recovered_1

abbrev recovered_2
    (g : Fin m → (Fin n → ℝ) → EReal) (xTilde : Fin n → ℝ) : IneqSpace :=
  toLp 2 (fun i : Fin m ↦ EReal.toReal (g i xTilde))

/-  The affine equality residual `A xTilde + b`, viewed in the Euclidean space
`EuclideanSpace ℝ (Fin p)`. -/

example : @recovered_2 = @_root_.inequalityConstraintVec := rfl
#print axioms recovered_2

abbrev recovered_3
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ) (xTilde : Fin n → ℝ) : EqSpace :=
  toLp 2 (A *ᵥ xTilde + b)

/-  The inequality-multiplier vector `y`, viewed in the Euclidean space
`EuclideanSpace ℝ (Fin m)`. -/

example : @recovered_3 = @_root_.equalityResidualVec := rfl
#print axioms recovered_3

abbrev recovered_4 (y : Fin m → ℝ) : IneqSpace :=
  toLp 2 y

/-  The equality-multiplier vector `z`, viewed in the Euclidean space
`EuclideanSpace ℝ (Fin p)`. -/

example : @recovered_4 = @_root_.inequalityMultiplierVec := rfl
#print axioms recovered_4

abbrev recovered_5 (z : Fin p → ℝ) : EqSpace :=
  toLp 2 z


example : @recovered_5 = @_root_.equalityMultiplierVec := rfl
#print axioms recovered_5
variable
  {X : Set (Fin n → ℝ)}
  {yStar : Fin m → ℝ} {zStar : Fin p → ℝ}

/- Theorem 3.26 is `source-facing` in the affine-constrained perturbation/penalty API. Its
`core/canonical` owner abstraction is `IsDualOptimalSolution`; the chapter perturbation owner
`value_function` and the bridge theorem
`isDualOptimalSolution_iff_neg_pair_mem_subdifferential_zero` from
`Theorem_3_24` explain why this owner is canonical. This file keeps only the source-facing penalty
estimates and does not add a parallel local owner API on top of those declarations. -/
recall IsDualOptimalSolution
recall IsPrimalOptimalValue
recall isDualOptimalSolution_iff_neg_pair_mem_subdifferential_zero
recall is_convex_function
-- Leansearch only surfaced generic norm-dual bounds, not a more canonical penalty-bound theorem,
-- so this item stays on the local `IsDualOptimalSolution` / `value_function` chapter API.
-- The source display (3.68) writes `‖g(x̃)‖₂`; all label-associated clauses keep that explicit
-- Euclidean vector `inequalityConstraintVec g xTilde = toLp 2 (fun i ↦ (g i xTilde).toReal)` in
-- their public penalty hypothesis. The proof-side helper layer may still pass to the positive-part
-- residual `positivePartIneqResidualVec g xTilde`, matching the actual violation quantity
-- controlled by the proof.

/-  Objective-gap clause of Theorem 3.26: under the source strong-duality preamble and the
penalized estimate (3.68), the objective gap at `x̃` is bounded by `δ`. -/

theorem recovered_6
    (hX_nonempty : X.Nonempty)
    (hX_convex : Convex ℝ X)
    (hf_convex : is_convex_function f)
    (hf_ne_bot : ∀ x : Fin n → ℝ, f x ≠ ⊥)
    (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hg_ne_bot : ∀ i : Fin m, ∀ x : Fin n → ℝ, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hDual : IsDualOptimalSolution X f g A b fOpt yStar zStar)
    (hxTilde : xTilde ∈ X)
    (hfTilde_ne_top : f xTilde ≠ ⊤)
    (hfTilde_ne_bot : f xTilde ≠ ⊥)
    (hgTilde_ne_top : ∀ i : Fin m, g i xTilde ≠ ⊤)
    (hgTilde_ne_bot : ∀ i : Fin m, g i xTilde ≠ ⊥)
    (hPenalty :
      (f xTilde).toReal - fOpt
        + rho1 * ‖inequalityConstraintVec g xTilde‖
        + rho2 * ‖equalityResidualVec A b xTilde‖ ≤ delta)
    (hDeltaPos : 0 < delta)
    (hRho1 : 2 * ‖inequalityMultiplierVec yStar‖ ≤ rho1)
    (hRho2 : 2 * ‖equalityMultiplierVec zStar‖ ≤ rho2) :
    (f xTilde).toReal - fOpt ≤ delta := by
  first
  | exact _root_.objective_gap_le_of_penalized_bound
  | exact _root_.objective_gap_le_of_penalized_bound (hX_nonempty := hX_nonempty) (hX_convex := hX_convex) (hf_convex := hf_convex) (hf_ne_bot := hf_ne_bot) (hg_convex := hg_convex) (hg_ne_bot := hg_ne_bot) (hPrimal := hPrimal) (hDual := hDual) (hxTilde := hxTilde) (hfTilde_ne_top := hfTilde_ne_top) (hfTilde_ne_bot := hfTilde_ne_bot) (hgTilde_ne_top := hgTilde_ne_top) (hgTilde_ne_bot := hgTilde_ne_bot) (hPenalty := hPenalty) (hDeltaPos := hDeltaPos) (hRho1 := hRho1) (hRho2 := hRho2)
  | solve | apply _root_.objective_gap_le_of_penalized_bound <;> assumption

#print axioms recovered_6

lemma recovered_7
    (g : Fin m → (Fin n → ℝ) → EReal) (xTilde : Fin n → ℝ) :
    ‖positivePartIneqResidualVec g xTilde‖ ≤ ‖inequalityConstraintVec g xTilde‖ := by
  first
  | exact _root_.positivePartIneqResidualVec_norm_le_constraintNorm
  | exact _root_.positivePartIneqResidualVec_norm_le_constraintNorm (g := g) (xTilde := xTilde)
  | solve | apply _root_.positivePartIneqResidualVec_norm_le_constraintNorm <;> assumption

#print axioms recovered_7

theorem recovered_8
    (hPenalty :
      (f xTilde).toReal - fOpt
        + rho1 * ‖inequalityConstraintVec g xTilde‖
        + rho2 * ‖equalityResidualVec A b xTilde‖ ≤ delta)
    (hRho1Nonneg : 0 ≤ rho1) :
    (f xTilde).toReal - fOpt
      + rho1 * ‖positivePartIneqResidualVec g xTilde‖
      + rho2 * ‖equalityResidualVec A b xTilde‖ ≤ delta := by
  first
  | exact _root_.positive_part_penalized_bound_of_penalized_bound
  | exact _root_.positive_part_penalized_bound_of_penalized_bound (hPenalty := hPenalty) (hRho1Nonneg := hRho1Nonneg)
  | solve | apply _root_.positive_part_penalized_bound_of_penalized_bound <;> assumption

#print axioms recovered_8

lemma recovered_9
    (hxTilde : xTilde ∈ X)
    (hgTilde_ne_top : ∀ i : Fin m, g i xTilde ≠ ⊤)
    (hgTilde_ne_bot : ∀ i : Fin m, g i xTilde ≠ ⊥) :
    toLp 2 xTilde ∈
      value_function_feasible_set
        (toLp 2 '' X)
        (fun i x ↦ g i (WithLp.ofLp x))
        A.toEuclideanLin
        (toLp 2 b)
        (positivePartIneqResidualVec g xTilde)
        (equalityResidualVec A b xTilde) := by
  first
  | exact _root_.xTilde_mem_valueFunctionFeasibleSet_positivePart
  | exact _root_.xTilde_mem_valueFunctionFeasibleSet_positivePart (hxTilde := hxTilde) (hgTilde_ne_top := hgTilde_ne_top) (hgTilde_ne_bot := hgTilde_ne_bot)
  | solve | apply _root_.xTilde_mem_valueFunctionFeasibleSet_positivePart <;> assumption

#print axioms recovered_9

theorem recovered_10
    (hDual : IsDualOptimalSolution X f g A b fOpt yStar zStar)
    (hxTilde : xTilde ∈ X)
    (hfTilde_ne_top : f xTilde ≠ ⊤)
    (hfTilde_ne_bot : f xTilde ≠ ⊥)
    (hgTilde_ne_top : ∀ i : Fin m, g i xTilde ≠ ⊤)
    (hgTilde_ne_bot : ∀ i : Fin m, g i xTilde ≠ ⊥)
    (hPenalty :
      (f xTilde).toReal - fOpt
        + rho1 * ‖positivePartIneqResidualVec g xTilde‖
        + rho2 * ‖equalityResidualVec A b xTilde‖ ≤ delta)
    :
    (rho1 - ‖inequalityMultiplierVec yStar‖) * ‖positivePartIneqResidualVec g xTilde‖
      + (rho2 - ‖equalityMultiplierVec zStar‖) * ‖equalityResidualVec A b xTilde‖ ≤ delta := by
  first
  | exact _root_.combined_residual_bound_of_penalized_bound
  | exact _root_.combined_residual_bound_of_penalized_bound (hDual := hDual) (hxTilde := hxTilde) (hfTilde_ne_top := hfTilde_ne_top) (hfTilde_ne_bot := hfTilde_ne_bot) (hgTilde_ne_top := hgTilde_ne_top) (hgTilde_ne_bot := hgTilde_ne_bot) (hPenalty := hPenalty)
  | solve | apply _root_.combined_residual_bound_of_penalized_bound <;> assumption

#print axioms recovered_10

theorem recovered_11
    (hX_nonempty : X.Nonempty)
    (hX_convex : Convex ℝ X)
    (hf_convex : is_convex_function f)
    (hf_ne_bot : ∀ x : Fin n → ℝ, f x ≠ ⊥)
    (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hg_ne_bot : ∀ i : Fin m, ∀ x : Fin n → ℝ, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hDual : IsDualOptimalSolution X f g A b fOpt yStar zStar)
    (hxTilde : xTilde ∈ X)
    (hfTilde_ne_top : f xTilde ≠ ⊤)
    (hfTilde_ne_bot : f xTilde ≠ ⊥)
    (hgTilde_ne_top : ∀ i : Fin m, g i xTilde ≠ ⊤)
    (hgTilde_ne_bot : ∀ i : Fin m, g i xTilde ≠ ⊥)
    (hPenalty :
      (f xTilde).toReal - fOpt
        + rho1 * ‖inequalityConstraintVec g xTilde‖
        + rho2 * ‖equalityResidualVec A b xTilde‖ ≤ delta)
    (hDeltaPos : 0 < delta)
    (hRho1 : 2 * ‖inequalityMultiplierVec yStar‖ ≤ rho1)
    (hRho2 : 2 * ‖equalityMultiplierVec zStar‖ ≤ rho2)
    (hRho1Pos : 0 < rho1)
    :
    ‖positivePartIneqResidualVec g xTilde‖ ≤ (2 / rho1) * delta := by
  first
  | exact _root_.positive_constraint_violation_le_two_div_rho1_of_penalized_bound
  | exact _root_.positive_constraint_violation_le_two_div_rho1_of_penalized_bound (hX_nonempty := hX_nonempty) (hX_convex := hX_convex) (hf_convex := hf_convex) (hf_ne_bot := hf_ne_bot) (hg_convex := hg_convex) (hg_ne_bot := hg_ne_bot) (hPrimal := hPrimal) (hDual := hDual) (hxTilde := hxTilde) (hfTilde_ne_top := hfTilde_ne_top) (hfTilde_ne_bot := hfTilde_ne_bot) (hgTilde_ne_top := hgTilde_ne_top) (hgTilde_ne_bot := hgTilde_ne_bot) (hPenalty := hPenalty) (hDeltaPos := hDeltaPos) (hRho1 := hRho1) (hRho2 := hRho2) (hRho1Pos := hRho1Pos)
  | solve | apply _root_.positive_constraint_violation_le_two_div_rho1_of_penalized_bound <;> assumption

#print axioms recovered_11

theorem recovered_12
    (hX_nonempty : X.Nonempty)
    (hX_convex : Convex ℝ X)
    (hf_convex : is_convex_function f)
    (hf_ne_bot : ∀ x : Fin n → ℝ, f x ≠ ⊥)
    (hg_convex : ∀ i : Fin m, is_convex_function (g i))
    (hg_ne_bot : ∀ i : Fin m, ∀ x : Fin n → ℝ, g i x ≠ ⊥)
    (hPrimal : IsPrimalOptimalValue X f g A b fOpt)
    (hDual : IsDualOptimalSolution X f g A b fOpt yStar zStar)
    (hxTilde : xTilde ∈ X)
    (hfTilde_ne_top : f xTilde ≠ ⊤)
    (hfTilde_ne_bot : f xTilde ≠ ⊥)
    (hgTilde_ne_top : ∀ i : Fin m, g i xTilde ≠ ⊤)
    (hgTilde_ne_bot : ∀ i : Fin m, g i xTilde ≠ ⊥)
    (hPenalty :
      (f xTilde).toReal - fOpt
        + rho1 * ‖inequalityConstraintVec g xTilde‖
        + rho2 * ‖equalityResidualVec A b xTilde‖ ≤ delta)
    (hDeltaPos : 0 < delta)
    (hRho1 : 2 * ‖inequalityMultiplierVec yStar‖ ≤ rho1)
    (hRho2 : 2 * ‖equalityMultiplierVec zStar‖ ≤ rho2)
    (hRho2Pos : 0 < rho2)
    :
    ‖equalityResidualVec A b xTilde‖ ≤ (2 / rho2) * delta := by
  first
  | exact _root_.equality_constraint_residual_le_two_div_rho2_of_penalized_bound
  | exact _root_.equality_constraint_residual_le_two_div_rho2_of_penalized_bound (hX_nonempty := hX_nonempty) (hX_convex := hX_convex) (hf_convex := hf_convex) (hf_ne_bot := hf_ne_bot) (hg_convex := hg_convex) (hg_ne_bot := hg_ne_bot) (hPrimal := hPrimal) (hDual := hDual) (hxTilde := hxTilde) (hfTilde_ne_top := hfTilde_ne_top) (hfTilde_ne_bot := hfTilde_ne_bot) (hgTilde_ne_top := hgTilde_ne_top) (hgTilde_ne_bot := hgTilde_ne_bot) (hPenalty := hPenalty) (hDeltaPos := hDeltaPos) (hRho1 := hRho1) (hRho2 := hRho2) (hRho2Pos := hRho2Pos)
  | solve | apply _root_.equality_constraint_residual_le_two_div_rho2_of_penalized_bound <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_4ab415a77b8c77f1365cbd97
