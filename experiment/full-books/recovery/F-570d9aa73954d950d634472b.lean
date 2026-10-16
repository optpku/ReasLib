import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_15
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_570d9aa73954d950d634472b



-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open WithLp (toLp)

noncomputable section

section

variable {m n : ℕ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)
local notation "X" => Fin n → ℝ

/- Algorithm 8.15 is `source-facing`: the textbook specifies the score vector
`v = c + Aᵀ λ^k`, an index-selection rule choosing a minimizing coordinate of `v`, the associated
simplex vertex `x^k = e_{i_k}`, and the normalized projected update of the dual multiplier.
Domain sampling against the surrounding Chapter 8 files shows that the natural owner is the
recursive multiplier sequence itself, while the minimizing-index condition should remain a separate
admissibility predicate on the selection rule instead of being hidden behind a noncanonical
`argmin` choice. -/

/-  The LP score vector `v = c + Aᵀ λ` attached to a dual multiplier `λ`. -/

def recovered_0
    (A : Matrix (Fin m) (Fin n) ℝ) (c : X) (lam : Fin m → NNReal) : X :=
  c + Aᵀ *ᵥ fun i ↦ (lam i : ℝ)

-- Proof sketch: unfold `dual_projected_subgradient_lp_score_vector`; its `i`-th coordinate is
-- the `i`-th coordinate of `c + Aᵀ λ`.
/-  Evaluating `dual_projected_subgradient_lp_score_vector A c lam` at `i` returns the `i`-th
coordinate of `c + Aᵀ λ`. -/

example : @recovered_0 = @_root_.dual_projected_subgradient_lp_score_vector := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : Matrix (Fin m) (Fin n) ℝ) (c : X) (lam : Fin m → NNReal) (i : Fin n) :
    dual_projected_subgradient_lp_score_vector A c lam i =
      c i + (Aᵀ *ᵥ fun j ↦ (lam j : ℝ)) i := by
  first
  | exact _root_.dual_projected_subgradient_lp_score_vector_apply
  | solve | apply _root_.dual_projected_subgradient_lp_score_vector_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) : Fin n :=
  iSel lam

/-  The simplex vertex `e_i` selected by the minimizing-index rule at the multiplier `λ`. -/

example : @recovered_2 = @_root_.dual_projected_subgradient_lp_selected_index := rfl
#print axioms recovered_2

def recovered_3
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) : X :=
  Pi.single (dual_projected_subgradient_lp_selected_index iSel lam) 1

-- Proof sketch: unfold `dual_projected_subgradient_lp_primal_vertex`; the chosen primal point is
-- definitionally the standard basis vector at the selected index.
/-  The primal vertex chosen at `λ` is exactly the standard basis vector at the selected index. -/

example : @recovered_3 = @_root_.dual_projected_subgradient_lp_primal_vertex := rfl
#print axioms recovered_3

@[simp] theorem recovered_4
    (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal) :
    dual_projected_subgradient_lp_primal_vertex iSel lam =
      Pi.single (dual_projected_subgradient_lp_selected_index iSel lam) 1 := by
  first
  | exact _root_.dual_projected_subgradient_lp_primal_vertex_eq
  | solve | apply _root_.dual_projected_subgradient_lp_primal_vertex_eq <;> assumption

#print axioms recovered_4

def recovered_5
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : X) : Λ :=
  toLp 2 (A *ᵥ x - b)

-- Proof sketch: unfold `dual_projected_subgradient_lp_residual_vector`; the `i`-th coordinate is
-- definitionally `(A x - b)_i`.
/-  Evaluating `dual_projected_subgradient_lp_residual_vector A b x` at `i` returns
`(A x - b)_i`. -/

example : @recovered_5 = @_root_.dual_projected_subgradient_lp_residual_vector := rfl
#print axioms recovered_5

@[simp] theorem recovered_6
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : X) (i : Fin m) :
    dual_projected_subgradient_lp_residual_vector A b x i = (A *ᵥ x) i - b i := by
  first
  | exact _root_.dual_projected_subgradient_lp_residual_vector_apply
  | solve | apply _root_.dual_projected_subgradient_lp_residual_vector_apply <;> assumption

#print axioms recovered_6

def recovered_7
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (k : ℕ) (lam : Fin m → NNReal) :
    Fin m → NNReal :=
  let x := dual_projected_subgradient_lp_primal_vertex iSel lam
  fun i ↦
    Real.toNNReal
      ((lam i : ℝ) +
        (1 / Real.sqrt (((k + 1 : ℕ) : ℝ))) *
          (dual_projected_subgradient_lp_residual_vector A b x i /
            ‖dual_projected_subgradient_lp_residual_vector A b x‖))

/-  Algorithm 8.15: given an initial multiplier `λ⁰ ∈ ℝ_+^m` and a rule selecting for each
multiplier `λ` an index minimizing the score vector `v = c + Aᵀ λ`, the dual projected
subgradient method for `(LP)` generates the multiplier sequence `λ^k` by setting
`x^k = e_{i_k}` and updating
`λ^{k+1} = [λ^k + (1 / √(k + 1)) (A x^k - b) / ‖A x^k - b‖₂]_+`. -/

example : @recovered_7 = @_root_.dual_projected_subgradient_lp_multiplier_update := rfl
#print axioms recovered_7

def recovered_8
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) : ℕ → Fin m → NNReal
  | 0 => lam0
  | k + 1 =>
      let lamk := dual_projected_subgradient_lp_method A b iSel lam0 k
      dual_projected_subgradient_lp_multiplier_update A b iSel k lamk

/-  The index selected by the minimizing-coordinate rule at iteration `k`. -/

example : @recovered_8 = @_root_.dual_projected_subgradient_lp_method := by
  funext m n A b iSel lam0 k
  cases k <;> rfl
#print axioms recovered_8

def recovered_9
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ) : Fin n :=
  dual_projected_subgradient_lp_selected_index iSel
    (dual_projected_subgradient_lp_method A b iSel lam0 k)

/-  The primal iterate `x^k = e_{i_k}` associated to the current dual multiplier iterate. -/

example : @recovered_9 = @_root_.dual_projected_subgradient_lp_selected_index_iterate := rfl
#print axioms recovered_9

def recovered_10
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ) : X :=
  dual_projected_subgradient_lp_primal_vertex iSel
    (dual_projected_subgradient_lp_method A b iSel lam0 k)

/-  A minimizing-index rule is admissible when it always chooses a coordinate attaining the
minimum of the LP score vector `v = c + Aᵀ λ`. -/

example : @recovered_10 = @_root_.dual_projected_subgradient_lp_primal_iterate := rfl
#print axioms recovered_10

def recovered_11
    (A : Matrix (Fin m) (Fin n) ℝ) (c : X)
    (iSel : (Fin m → NNReal) → Fin n) : Prop :=
  ∀ lam : Fin m → NNReal, ∀ j : Fin n,
    dual_projected_subgradient_lp_score_vector A c lam
        (dual_projected_subgradient_lp_selected_index iSel lam) ≤
      dual_projected_subgradient_lp_score_vector A c lam j


example : @recovered_11 = @_root_.dual_projected_subgradient_lp_index_rule_is_admissible := rfl
#print axioms recovered_11
section

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : X)
variable (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal)

local notation "lam[" k "]" =>
  dual_projected_subgradient_lp_method A b iSel lam0 k

local notation "i[" k "]" =>
  dual_projected_subgradient_lp_selected_index_iterate A b iSel lam0 k

local notation "x[" k "]" =>
  dual_projected_subgradient_lp_primal_iterate A b iSel lam0 k

-- Proof sketch: unfold the recursive definition of `dual_projected_subgradient_lp_method` at
-- `0`.
/-  The dual projected-subgradient multiplier sequence starts at the prescribed initial
multiplier. -/

@[simp] theorem recovered_12 :
    lam[0] = lam0 := by
  first
  | exact _root_.dual_projected_subgradient_lp_method_zero
  | solve | apply _root_.dual_projected_subgradient_lp_method_zero <;> assumption

#print axioms recovered_12

@[simp] theorem recovered_13 (k : ℕ) :
    i[k] = dual_projected_subgradient_lp_selected_index iSel lam[k] := by
  first
  | exact _root_.dual_projected_subgradient_lp_selected_index_iterate_eq
  | solve | apply _root_.dual_projected_subgradient_lp_selected_index_iterate_eq <;> assumption

#print axioms recovered_13

@[simp] theorem recovered_14 (k : ℕ) :
    x[k] = dual_projected_subgradient_lp_primal_vertex iSel lam[k] := by
  first
  | exact _root_.dual_projected_subgradient_lp_primal_iterate_eq
  | solve | apply _root_.dual_projected_subgradient_lp_primal_iterate_eq <;> assumption

#print axioms recovered_14

theorem recovered_15 (k : ℕ) :
    lam[k + 1] =
      dual_projected_subgradient_lp_multiplier_update A b iSel k lam[k] := by
  first
  | exact _root_.dual_projected_subgradient_lp_method_succ
  | solve | apply _root_.dual_projected_subgradient_lp_method_succ <;> assumption

#print axioms recovered_15

theorem recovered_16
    (c : X) (h : dual_projected_subgradient_lp_index_rule_is_admissible A c iSel) (k : ℕ)
    (j : Fin n) :
    dual_projected_subgradient_lp_score_vector A c lam[k] i[k] ≤
      dual_projected_subgradient_lp_score_vector A c lam[k] j := by
  first
  | exact _root_.dual_projected_subgradient_lp_selected_index_iterate_minimizes
  | solve | apply _root_.dual_projected_subgradient_lp_selected_index_iterate_minimizes <;> assumption

#print axioms recovered_16
end

end


end


end Recovery_F_570d9aa73954d950d634472b
