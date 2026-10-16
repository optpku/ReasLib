import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_14
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0fc4e89fc9aa784d13d1c9ef



-- Declarations for this item will be appended below by the statement pipeline.

universe u

open scoped BigOperators

noncomputable section

section

variable {E : Type u} {m : ℕ}
variable [NormedAddCommGroup E]

local notation "Λ" => EuclideanSpace ℝ (Fin m)

/- Algorithm 8.14 is `source-facing`: the textbook specifies the dual multiplier iterate `λ^k`,
the chosen primal minimizer `x^k ∈ argmin_X L(·, λ^k)`, and the normalized positive-part update
driven by the Euclidean constraint vector `g(x^k)`. The new public objects here are the explicit
constraint vector, one-step multiplier update, and recursive multiplier sequence itself, while the
Lagrangian minimization step is recorded directly through `IsMinOn` on the displayed objective. -/

/-  The constraint vector `g(x)` attached to a primal point `x`, viewed in the Euclidean
multiplier space `ℝ^m`. -/

def recovered_0
    (g : Fin m → E → ℝ) (x : E) : Λ :=
  WithLp.toLp 2 (fun i ↦ g i x)

-- Proof sketch: unfold `dual_projected_subgradient_constraint_vector`; the `i`-th coordinate is
-- definitionally the `i`-th constraint value `g i x`.
/-  Evaluating `dual_projected_subgradient_constraint_vector g x` at `i` returns `g_i(x)`. -/

example : @recovered_0 = @_root_.dual_projected_subgradient_constraint_vector := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (g : Fin m → E → ℝ) (x : E) (i : Fin m) :
    dual_projected_subgradient_constraint_vector g x i = g i x := by
  first
  | exact _root_.dual_projected_subgradient_constraint_vector_apply
  | solve | apply _root_.dual_projected_subgradient_constraint_vector_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (g : Fin m → E → ℝ) (γ : ℝ) (lam : Fin m → NNReal) (x : E) : Fin m → NNReal :=
  fun i ↦
    Real.toNNReal
      ((lam i : ℝ) +
        γ * dual_projected_subgradient_constraint_vector g x i /
          ‖dual_projected_subgradient_constraint_vector g x‖)

-- Proof sketch: unfold `dual_projected_subgradient_multiplier_update`; the `i`-th coordinate is
-- definitionally the coordinatewise positive part of
-- `(λ i : ℝ) + γ * g_i(x) / ‖g(x)‖`.
/-  The `i`-th coordinate of the multiplier update is the positive part of the normalized
subgradient step in that coordinate. -/

example : @recovered_2 = @_root_.dual_projected_subgradient_multiplier_update := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (g : Fin m → E → ℝ) (γ : ℝ) (lam : Fin m → NNReal) (x : E) (i : Fin m) :
    dual_projected_subgradient_multiplier_update g γ lam x i =
      Real.toNNReal
        ((lam i : ℝ) +
          γ * dual_projected_subgradient_constraint_vector g x i /
            ‖dual_projected_subgradient_constraint_vector g x‖) := by
  first
  | exact _root_.dual_projected_subgradient_multiplier_update_apply
  | solve | apply _root_.dual_projected_subgradient_multiplier_update_apply <;> assumption

#print axioms recovered_3

def recovered_4
    (X : Set E) (g : Fin m → E → ℝ)
    (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) (lam0 : Fin m → NNReal) :
    ℕ → Fin m → NNReal
  | 0 => lam0
  | k + 1 =>
      let lamk := dual_projected_subgradient_method X g xSel γ lam0 k
      let xk := xSel lamk
      if dual_projected_subgradient_constraint_vector g (xk : E) = 0 then
        lamk
      else
        dual_projected_subgradient_multiplier_update g (γ k) lamk xk

/-  The primal point selected from `argmin_X (f + λ^T g)` at the current multiplier iterate. -/

example : @recovered_4 = @_root_.dual_projected_subgradient_method := by
  funext E m X g xSel γ lam0 k
  cases k <;> rfl
#print axioms recovered_4

def recovered_5
    (X : Set E) (g : Fin m → E → ℝ)
    (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) (lam0 : Fin m → NNReal)
    (k : ℕ) : {x // x ∈ X} :=
  xSel (dual_projected_subgradient_method X g xSel γ lam0 k)

/-  A selection rule and stepsize sequence are admissible for the dual projected subgradient
method when every stepsize is positive and each selected point minimizes the corresponding
Lagrangian over `X`. -/

example : @recovered_5 = @_root_.dual_projected_subgradient_primal_iterate := rfl
#print axioms recovered_5

def recovered_6
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ)
    (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < γ k) ∧
    ∀ lam : Fin m → NNReal,
      IsMinOn (fun x ↦ f x + ∑ i, (lam i : ℝ) * g i x) X (xSel lam : E)


example : @recovered_6 = @_root_.dual_projected_subgradient_method_is_admissible := rfl
#print axioms recovered_6
section

variable (X : Set E) (g : Fin m → E → ℝ)
variable (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) (lam0 : Fin m → NNReal)

local notation "lam[" k "]" =>
  dual_projected_subgradient_method X g xSel γ lam0 k

local notation "x[" k "]" =>
  dual_projected_subgradient_primal_iterate X g xSel γ lam0 k

-- Proof sketch: unfold the recursive definition of `dual_projected_subgradient_method` at `0`.
/-  The dual projected-subgradient multiplier sequence starts at the prescribed initial multiplier.
-/

@[simp] theorem recovered_7 :
    lam[0] = lam0 := by
  first
  | exact _root_.dual_projected_subgradient_method_zero
  | solve | apply _root_.dual_projected_subgradient_method_zero <;> assumption

#print axioms recovered_7

@[simp] theorem recovered_8 (k : ℕ) :
    x[k] = xSel lam[k] := by
  first
  | exact _root_.dual_projected_subgradient_primal_iterate_eq
  | solve | apply _root_.dual_projected_subgradient_primal_iterate_eq <;> assumption

#print axioms recovered_8

theorem recovered_9
    (k : ℕ)
    (hk : dual_projected_subgradient_constraint_vector g (x[k] : E) = 0) :
    lam[k + 1] = lam[k] := by
  first
  | exact _root_.dual_projected_subgradient_method_succ_of_constraint_vector_eq_zero
  | solve | apply _root_.dual_projected_subgradient_method_succ_of_constraint_vector_eq_zero <;> assumption

#print axioms recovered_9

theorem recovered_10
    (k : ℕ)
    (hk : dual_projected_subgradient_constraint_vector g (x[k] : E) ≠ 0) :
    lam[k + 1] =
      dual_projected_subgradient_multiplier_update g (γ k) lam[k] x[k] := by
  first
  | exact _root_.dual_projected_subgradient_method_succ_of_constraint_vector_ne_zero
  | solve | apply _root_.dual_projected_subgradient_method_succ_of_constraint_vector_ne_zero <;> assumption

#print axioms recovered_10

theorem recovered_11
    {f : E → ℝ}
    (h : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (k : ℕ) :
    0 < γ k := by
  exact _root_.dual_projected_subgradient_method_stepsize_pos (E := E) X g xSel γ h k

#print axioms recovered_11

theorem recovered_12
    {f : E → ℝ}
    (h : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (k : ℕ) :
    IsMinOn (fun x ↦ f x + ∑ i, (lam[k] i : ℝ) * g i x) X (x[k] : E) := by
  first
  | exact _root_.dual_projected_subgradient_primal_iterate_isMinOn
  | solve | apply _root_.dual_projected_subgradient_primal_iterate_isMinOn <;> assumption

#print axioms recovered_12
end

end


end


end Recovery_F_0fc4e89fc9aa784d13d1c9ef
