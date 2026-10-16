import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_737d6bd24175b06e2aa0eb3b



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

variable {m n : ℕ}

local notation "E" => Fin n → ℝ

/- Algorithm 8.9 is `source-facing` in the linear convex-feasibility API. As in Algorithm 8.6,
the canonical owner is the recursive iterate sequence itself, while the maximizing-row condition
is recorded separately as an admissibility predicate on the row-selection rule rather than hidden
behind a noncanonical argmax choice. The ambient space is kept in the coordinate model
`Fin n → ℝ`, since the source item simultaneously uses row inner products `aᵢᵀ x` and the
coordinatewise positive part `[x]_+ = x⁺`. -/

/-  The normalized residual of the `j`-th affine row `a_jᵀ x = b_j` at `x`. -/

def recovered_0
    (a : Fin m → E) (b : Fin m → ℝ) (x : E) (j : Fin m) : ℝ :=
  |dotProduct (a j) x - b j| / ‖a j‖

-- Proof sketch: unfold `normalized_row_residual`; it is definitionally the normalized absolute
-- affine-row violation `|a_jᵀ x - b_j| / ‖a_j‖`.
/-  Evaluating `normalized_row_residual` gives the normalized absolute violation
`|a_jᵀ x - b_j| / ‖a_j‖`. -/

example : @recovered_0 = @_root_.normalized_row_residual := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (a : Fin m → E) (b : Fin m → ℝ) (x : E) (j : Fin m) :
    normalized_row_residual a b x j = |dotProduct (a j) x - b j| / ‖a j‖ := by
  first
  | exact _root_.normalized_row_residual_eq
  | solve | apply _root_.normalized_row_residual_eq <;> assumption

#print axioms recovered_1

def recovered_2
    (a : Fin m → E) (b : Fin m → ℝ) (i : ℕ → E → Fin m) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      let xk := greedy_linear_feasibility_projection_method a b i x0 k
      let ik := i k xk
      if normalized_row_residual a b xk ik > ‖xk - xk⁺‖ then
        xk - ((dotProduct (a ik) xk - b ik) / ‖a ik‖ ^ (2 : ℕ)) • a ik
      else
        xk⁺

/-  A row-selection rule is admissible for the greedy linear-feasibility projection method when,
at each current iterate `x^k`, the selected row attains the maximum of the normalized residual
profile `j ↦ |a_jᵀ x^k - b_j| / ‖a_j‖`. -/

example : @recovered_2 = @_root_.greedy_linear_feasibility_projection_method := by
  funext m n a b i x0 k
  cases k <;> rfl
#print axioms recovered_2

def recovered_3
    (a : Fin m → E) (b : Fin m → ℝ) (i : ℕ → E → Fin m) (x0 : E) : Prop :=
  ∀ k,
    let xk := greedy_linear_feasibility_projection_method a b i x0 k
    ∀ j : Fin m,
      normalized_row_residual a b xk j ≤ normalized_row_residual a b xk (i k xk)


example : @recovered_3 = @_root_.greedy_linear_feasibility_projection_method_is_admissible := rfl
#print axioms recovered_3
section

variable (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
  (i : ℕ → (Fin n → ℝ) → Fin m) (x0 : Fin n → ℝ)

local notation "x[" k "]" => greedy_linear_feasibility_projection_method a b i x0 k

-- Proof sketch: unfold the recursive definition of
-- `greedy_linear_feasibility_projection_method` at `0`.
/-  The greedy linear-feasibility projection sequence starts at the prescribed initial point. -/

theorem recovered_4 :
    x[0] = x0 := by
  first
  | exact _root_.greedy_linear_feasibility_projection_method_zero
  | solve | apply _root_.greedy_linear_feasibility_projection_method_zero <;> assumption

#print axioms recovered_4

theorem recovered_5 (k : ℕ) :
    x[k + 1] =
      if normalized_row_residual a b x[k] (i k x[k]) > ‖x[k] - x[k]⁺‖ then
        x[k] -
          ((dotProduct (a (i k x[k])) x[k] - b (i k x[k])) /
              ‖a (i k x[k])‖ ^ (2 : ℕ)) •
            a (i k x[k])
      else
        x[k]⁺ := by
  first
  | exact _root_.greedy_linear_feasibility_projection_method_succ
  | solve | apply _root_.greedy_linear_feasibility_projection_method_succ <;> assumption

#print axioms recovered_5

theorem recovered_6
    (h : greedy_linear_feasibility_projection_method_is_admissible a b i x0) (k : ℕ)
    (j : Fin m) :
    normalized_row_residual a b x[k] j ≤ normalized_row_residual a b x[k] (i k x[k]) := by
  first
  | exact _root_.greedy_linear_feasibility_projection_method_selected_row_maximizes
  | solve | apply _root_.greedy_linear_feasibility_projection_method_selected_row_maximizes <;> assumption

#print axioms recovered_6
end

end


end


end Recovery_F_737d6bd24175b06e2aa0eb3b
