import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a483ec73049cfc9dbe2601db

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name










-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open TwoDimensionalTV WithLp

noncomputable section

section

variable {m n : ℕ}

/- Semantic search note: `lean_leansearch` was unavailable in this environment, so this file uses
the Chapter 12 `TwoDimensionalTV` space owners together with mathlib's canonical `WithLp 2`
product owner for the horizontal/vertical dual pair. -/

/-  The raw horizontal forward-difference array `p^x`. -/

private def recovered_0 (x : MatrixSpace m n) : HorizontalSpace m n :=
  fun i j ↦ x i (Fin.castLE (Nat.sub_le n 1) j) - x i ⟨(j : ℕ) + 1, by omega⟩

/-  The raw horizontal forward-difference array is additive in `x`. -/

example : @recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_difference_data") := rfl
#print axioms recovered_0
abbrev horizontal_difference_data := @recovered_0

private theorem recovered_1 (x y : MatrixSpace m n) :
    horizontal_difference_data (x + y) =
      horizontal_difference_data x + horizontal_difference_data y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_difference_data_map_add")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_difference_data_map_add") (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_difference_data_map_add") <;> assumption

#print axioms recovered_1
abbrev horizontal_difference_data_map_add := @recovered_1

private theorem recovered_2 (a : ℝ) (x : MatrixSpace m n) :
    horizontal_difference_data (a • x) = a • horizontal_difference_data x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_difference_data_map_smul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_difference_data_map_smul") (a := a) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_difference_data_map_smul") <;> assumption

#print axioms recovered_2
abbrev horizontal_difference_data_map_smul := @recovered_2

def recovered_3 :
    MatrixSpace m n →ₗ[ℝ] HorizontalSpace m n where
  toFun := horizontal_difference_data
  map_add' := horizontal_difference_data_map_add
  map_smul' := horizontal_difference_data_map_smul

/-  Evaluating the horizontal forward-difference array gives
`p^x_(i,j) = x_(i,j) - x_(i,j+1)`. -/

example : @recovered_3 = @_root_.two_dimensional_total_variation_horizontal_difference := rfl
#print axioms recovered_3
abbrev two_dimensional_total_variation_horizontal_difference := @recovered_3

@[simp] theorem recovered_4
    (x : MatrixSpace m n) (i : Fin m) (j : Fin (n - 1)) :
    two_dimensional_total_variation_horizontal_difference x i j =
      x i (Fin.castLE (Nat.sub_le n 1) j) - x i ⟨(j : ℕ) + 1, by omega⟩ := by
  first
  | exact _root_.two_dimensional_total_variation_horizontal_difference_apply
  | exact _root_.two_dimensional_total_variation_horizontal_difference_apply (x := x) (i := i) (j := j)
  | solve | apply _root_.two_dimensional_total_variation_horizontal_difference_apply <;> assumption

#print axioms recovered_4
abbrev two_dimensional_total_variation_horizontal_difference_apply := @recovered_4

private def recovered_5 (x : MatrixSpace m n) : VerticalSpace m n :=
  fun i j ↦ x (Fin.castLE (Nat.sub_le m 1) i) j - x ⟨(i : ℕ) + 1, by omega⟩ j

/-  The raw vertical forward-difference array is additive in `x`. -/

example : @recovered_5 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_difference_data") := rfl
#print axioms recovered_5
abbrev vertical_difference_data := @recovered_5

private theorem recovered_6 (x y : MatrixSpace m n) :
    vertical_difference_data (x + y) =
      vertical_difference_data x + vertical_difference_data y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_difference_data_map_add")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_difference_data_map_add") (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_difference_data_map_add") <;> assumption

#print axioms recovered_6
abbrev vertical_difference_data_map_add := @recovered_6

private theorem recovered_7 (a : ℝ) (x : MatrixSpace m n) :
    vertical_difference_data (a • x) = a • vertical_difference_data x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_difference_data_map_smul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_difference_data_map_smul") (a := a) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_difference_data_map_smul") <;> assumption

#print axioms recovered_7
abbrev vertical_difference_data_map_smul := @recovered_7

def recovered_8 :
    MatrixSpace m n →ₗ[ℝ] VerticalSpace m n where
  toFun := vertical_difference_data
  map_add' := vertical_difference_data_map_add
  map_smul' := vertical_difference_data_map_smul

/-  Evaluating the vertical forward-difference array gives
`q^x_(i,j) = x_(i,j) - x_(i+1,j)`. -/

example : @recovered_8 = @_root_.two_dimensional_total_variation_vertical_difference := rfl
#print axioms recovered_8
abbrev two_dimensional_total_variation_vertical_difference := @recovered_8

@[simp] theorem recovered_9
    (x : MatrixSpace m n) (i : Fin (m - 1)) (j : Fin n) :
    two_dimensional_total_variation_vertical_difference x i j =
      x (Fin.castLE (Nat.sub_le m 1) i) j - x ⟨(i : ℕ) + 1, by omega⟩ j := by
  first
  | exact _root_.two_dimensional_total_variation_vertical_difference_apply
  | exact _root_.two_dimensional_total_variation_vertical_difference_apply (x := x) (i := i) (j := j)
  | solve | apply _root_.two_dimensional_total_variation_vertical_difference_apply <;> assumption

#print axioms recovered_9
abbrev two_dimensional_total_variation_vertical_difference_apply := @recovered_9

def recovered_10 : MatrixSpace m n →ₗ[ℝ] DualSpace m n :=
  ((WithLp.linearEquiv 2 ℝ (HorizontalSpace m n × VerticalSpace m n)).symm.toLinearMap).comp
    (two_dimensional_total_variation_horizontal_difference.prod
      two_dimensional_total_variation_vertical_difference)

/- Textbook notation for the two-dimensional TV difference operator. -/

example : @recovered_10 = @_root_.two_dimensional_total_variation_difference := rfl
#print axioms recovered_10
abbrev two_dimensional_total_variation_difference := @recovered_10
set_option quotPrecheck false in

/- Textbook notation for the Hilbert adjoint of the two-dimensional TV difference operator. -/
set_option quotPrecheck false in

/-  The first component of `A(x)` is the horizontal-difference array `p^x`. -/

@[simp] theorem recovered_11 (x : MatrixSpace m n) :
    (A[m, n] x).fst = two_dimensional_total_variation_horizontal_difference x := by
  first
  | exact _root_.two_dimensional_total_variation_difference_fst
  | exact _root_.two_dimensional_total_variation_difference_fst (x := x)
  | solve | apply _root_.two_dimensional_total_variation_difference_fst <;> assumption

#print axioms recovered_11
abbrev two_dimensional_total_variation_difference_fst := @recovered_11

@[simp] theorem recovered_12 (x : MatrixSpace m n) :
    (A[m, n] x).snd = two_dimensional_total_variation_vertical_difference x := by
  first
  | exact _root_.two_dimensional_total_variation_difference_snd
  | exact _root_.two_dimensional_total_variation_difference_snd (x := x)
  | solve | apply _root_.two_dimensional_total_variation_difference_snd <;> assumption

#print axioms recovered_12
abbrev two_dimensional_total_variation_difference_snd := @recovered_12

theorem recovered_13
    (g : DualSpace m n → ℝ) (d : MatrixSpace m n) (lam : ℝ) (x : MatrixSpace m n) :
    denoising_problem_objective d (fun z : DualSpace m n ↦ ↑(lam * g z)) A[m, n] x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + ↑(lam * g (A[m, n] x)) := by
  first
  | exact _root_.two_dimensional_total_variation_denoising_problem_objective_apply
  | exact _root_.two_dimensional_total_variation_denoising_problem_objective_apply (g := g) (d := d) (lam := lam) (x := x)
  | solve | apply _root_.two_dimensional_total_variation_denoising_problem_objective_apply <;> assumption

#print axioms recovered_13
abbrev two_dimensional_total_variation_denoising_problem_objective_apply := @recovered_13

def recovered_14 (z : DualSpace m n) : ℝ :=
  let p := z.fst
  let q := z.snd
  (∑ i : Fin m, ∑ j : Fin (n - 1),
      if hi : (i : ℕ) + 1 < m then
        Real.sqrt
          (p i j ^ (2 : ℕ) +
            q (i.castLT (Nat.lt_sub_iff_add_lt.mpr hi)) (Fin.castLE (Nat.sub_le n 1) j) ^
              (2 : ℕ))
      else
        |p i j|) +
    ∑ i : Fin (m - 1), ∑ j : Fin n, if (j : ℕ) + 1 < n then (0 : ℝ) else |q i j|

/-  Expanding `g₁` gives the textbook isotropic TV formula with interior Euclidean norms and
boundary absolute values. -/

example : @recovered_14 = @_root_.two_dimensional_total_variation_isotropic_regularizer := rfl
#print axioms recovered_14
abbrev two_dimensional_total_variation_isotropic_regularizer := @recovered_14

@[simp] theorem recovered_15
    (p : HorizontalSpace m n) (q : VerticalSpace m n) :
    two_dimensional_total_variation_isotropic_regularizer (toLp 2 (p, q)) =
      (∑ i : Fin m, ∑ j : Fin (n - 1),
        if hi : (i : ℕ) + 1 < m then
          Real.sqrt
            (p i j ^ (2 : ℕ) +
              q (i.castLT (Nat.lt_sub_iff_add_lt.mpr hi)) (Fin.castLE (Nat.sub_le n 1) j) ^
                (2 : ℕ))
        else
          |p i j|) +
        ∑ i : Fin (m - 1), ∑ j : Fin n, if (j : ℕ) + 1 < n then (0 : ℝ) else |q i j| := by
  first
  | exact _root_.two_dimensional_total_variation_isotropic_regularizer_apply
  | exact _root_.two_dimensional_total_variation_isotropic_regularizer_apply (p := p) (q := q)
  | solve | apply _root_.two_dimensional_total_variation_isotropic_regularizer_apply <;> assumption

#print axioms recovered_15
abbrev two_dimensional_total_variation_isotropic_regularizer_apply := @recovered_15

def recovered_16 (z : DualSpace m n) : ℝ :=
  let p := z.fst
  let q := z.snd
  (∑ i : Fin m, ∑ j : Fin (n - 1), |p i j|) +
    ∑ i : Fin (m - 1), ∑ j : Fin n, |q i j|

/-  Expanding `g_{ℓ¹}` gives the textbook anisotropic TV formula as the sum of the absolute
values of all horizontal and vertical differences. -/

example : @recovered_16 = @_root_.two_dimensional_total_variation_anisotropic_regularizer := rfl
#print axioms recovered_16
abbrev two_dimensional_total_variation_anisotropic_regularizer := @recovered_16

@[simp] theorem recovered_17
    (p : HorizontalSpace m n) (q : VerticalSpace m n) :
    two_dimensional_total_variation_anisotropic_regularizer (toLp 2 (p, q)) =
      (∑ i : Fin m, ∑ j : Fin (n - 1), |p i j|) +
        ∑ i : Fin (m - 1), ∑ j : Fin n, |q i j| := by
  first
  | exact _root_.two_dimensional_total_variation_anisotropic_regularizer_apply
  | exact _root_.two_dimensional_total_variation_anisotropic_regularizer_apply (p := p) (q := q)
  | solve | apply _root_.two_dimensional_total_variation_anisotropic_regularizer_apply <;> assumption

#print axioms recovered_17
abbrev two_dimensional_total_variation_anisotropic_regularizer_apply := @recovered_17

def recovered_18 (lam p q : ℝ) : ℝ :=
  1 - lam / max (Real.sqrt (p ^ (2 : ℕ) + q ^ (2 : ℕ))) lam

/-  Helper for Proposition 12.4: the proximal map of the two-dimensional Euclidean norm penalty is
the singleton given by the textbook isotropic shrinkage factor. -/

example : @recovered_18 = @_root_.two_dimensional_total_variation_isotropic_shrink_factor := rfl
#print axioms recovered_18
abbrev two_dimensional_total_variation_isotropic_shrink_factor := @recovered_18

private theorem recovered_19
    (lam : ℝ) (hlam : 0 ≤ lam) (a b : ℝ) :
    prox[fun y : EuclideanSpace ℝ (Fin 2) ↦ ↑(lam * ‖y‖)]
      (toLp 2 ![a, b]) =
        {toLp 2
          ![two_dimensional_total_variation_isotropic_shrink_factor lam a b * a,
            two_dimensional_total_variation_isotropic_shrink_factor lam a b * b]} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.two_dimensional_total_variation_pair_prox_eq_singleton")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.two_dimensional_total_variation_pair_prox_eq_singleton") (lam := lam) (hlam := hlam) (a := a) (b := b)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.two_dimensional_total_variation_pair_prox_eq_singleton") <;> assumption

#print axioms recovered_19
abbrev two_dimensional_total_variation_pair_prox_eq_singleton := @recovered_19

private theorem recovered_20
    (lam pa qb a b : ℝ) :
    proximal_objective
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ↑(lam * ‖y‖))
        (toLp 2 ![pa, qb]) (toLp 2 ![a, b]) =
      (((lam * Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ)) +
          (1 / 2 : ℝ) * (a - pa) ^ (2 : ℕ) +
          (1 / 2 : ℝ) * (b - qb) ^ (2 : ℕ) : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.pair_norm_proximal_objective_apply")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.pair_norm_proximal_objective_apply") (lam := lam) (pa := pa) (qb := qb) (a := a) (b := b)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.pair_norm_proximal_objective_apply") <;> assumption

#print axioms recovered_20
abbrev pair_norm_proximal_objective_apply := @recovered_20

private theorem recovered_21
    (lam pa qb a b : ℝ) :
    ∃ r : ℝ,
      proximal_objective
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ↑(lam * ‖y‖))
          (toLp 2 ![pa, qb]) (toLp 2 ![a, b]) = (r : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.pair_norm_proximal_objective_eq_coe")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.pair_norm_proximal_objective_eq_coe") (lam := lam) (pa := pa) (qb := qb) (a := a) (b := b)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.pair_norm_proximal_objective_eq_coe") <;> assumption

#print axioms recovered_21
abbrev pair_norm_proximal_objective_eq_coe := @recovered_21

private theorem recovered_22 {α : Type*} (s : Finset α) (φ : α → ℝ) :
    (((∑ a ∈ s, φ a : ℝ) : EReal)) = ∑ a ∈ s, ((φ a : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.ereal_coe_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.ereal_coe_sum") (α := α) (s := s) (φ := φ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.ereal_coe_sum") <;> assumption

#print axioms recovered_22
abbrev ereal_coe_sum := @recovered_22

private theorem recovered_23
    {α β : Type*} [Fintype α] [Fintype β] (φ : α → β → ℝ) :
    (((∑ a, ∑ b, φ a b : ℝ) : EReal)) = ∑ a, ∑ b, ((φ a b : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.ereal_coe_double_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.ereal_coe_double_sum") (α := α) (β := β) (φ := φ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.ereal_coe_double_sum") <;> assumption

#print axioms recovered_23
abbrev ereal_coe_double_sum := @recovered_23

private theorem recovered_24
    (x : HorizontalSpace m n) :
    ‖x‖ ^ (2 : ℕ) = ∑ i, ∑ j, x i j ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_matrix_frobenius_norm_sq_eq_sum_sq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_matrix_frobenius_norm_sq_eq_sum_sq") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_matrix_frobenius_norm_sq_eq_sum_sq") <;> assumption

#print axioms recovered_24
abbrev horizontal_matrix_frobenius_norm_sq_eq_sum_sq := @recovered_24

private theorem recovered_25
    (x : VerticalSpace m n) :
    ‖x‖ ^ (2 : ℕ) = ∑ i, ∑ j, x i j ^ (2 : ℕ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_matrix_frobenius_norm_sq_eq_sum_sq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_matrix_frobenius_norm_sq_eq_sum_sq") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_matrix_frobenius_norm_sq_eq_sum_sq") <;> assumption

#print axioms recovered_25
abbrev vertical_matrix_frobenius_norm_sq_eq_sum_sq := @recovered_25

private theorem recovered_26
    (p u : HorizontalSpace m n) (q v : VerticalSpace m n) :
    ((((1 / 2 : ℝ) * ‖(toLp 2 (u, v) : DualSpace m n) - toLp 2 (p, q)‖ ^ (2 : ℕ) : ℝ)) : EReal) =
      (∑ i : Fin m, ∑ j : Fin (n - 1),
        ((((1 / 2 : ℝ) * (u i j - p i j) ^ (2 : ℕ) : ℝ)) : EReal)) +
      ∑ i : Fin (m - 1), ∑ j : Fin n,
        ((((1 / 2 : ℝ) * (v i j - q i j) ^ (2 : ℕ) : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.tv_pair_quadratic_term_eq_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.tv_pair_quadratic_term_eq_sum") (p := p) (u := u) (q := q) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.tv_pair_quadratic_term_eq_sum") <;> assumption

#print axioms recovered_26
abbrev tv_pair_quadratic_term_eq_sum := @recovered_26

private theorem recovered_27
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) :
    proximal_objective
        (fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_anisotropic_regularizer z))
        (toLp 2 (p, q)) (toLp 2 (u, v)) =
      ((((∑ i : Fin m, ∑ j : Fin (n - 1),
          (lam * |u i j| + (1 / 2 : ℝ) * (u i j - p i j) ^ (2 : ℕ) : ℝ)) +
        ∑ i : Fin (m - 1), ∑ j : Fin n,
          (lam * |v i j| + (1 / 2 : ℝ) * (v i j - q i j) ^ (2 : ℕ) : ℝ) : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_proximal_objective_sum_formula")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_proximal_objective_sum_formula") (lam := lam) (p := p) (u := u) (q := q) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_proximal_objective_sum_formula") <;> assumption

#print axioms recovered_27
abbrev anisotropic_proximal_objective_sum_formula := @recovered_27

private theorem recovered_28 {k : ℕ} (i : Fin k) :
    Fin.castLE (Nat.sub_le (k + 1) 1) i = i.castSucc := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_sub_one_eq_castSucc")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_sub_one_eq_castSucc") (k := k) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_sub_one_eq_castSucc") <;> assumption

#print axioms recovered_28
abbrev castLE_sub_one_eq_castSucc := @recovered_28

private theorem recovered_29 {k : ℕ} (φ : Fin k → ℝ) :
    (∑ i : Fin k, if hi : (i : ℕ) + 1 < k then φ i else 0) =
      ∑ i : Fin (k - 1), φ (Fin.castLE (Nat.sub_le k 1) i) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_sum_eq_castLE_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_sum_eq_castLE_sum") (k := k) (φ := φ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_sum_eq_castLE_sum") <;> assumption

#print axioms recovered_29
abbrev interior_sum_eq_castLE_sum := @recovered_29

private theorem recovered_30 {k : ℕ}
    (ψ : ∀ i : Fin k, ((i : ℕ) + 1 < k) → ℝ) :
    (∑ i : Fin k, if hi : (i : ℕ) + 1 < k then ψ i hi else 0) =
      ∑ i : Fin (k - 1), ψ (Fin.castLE (Nat.sub_le k 1) i)
        (Nat.lt_sub_iff_add_lt.mp i.isLt) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.dependent_interior_sum_eq_castLE_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.dependent_interior_sum_eq_castLE_sum") (k := k) (ψ := ψ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.dependent_interior_sum_eq_castLE_sum") <;> assumption

#print axioms recovered_30
abbrev dependent_interior_sum_eq_castLE_sum := @recovered_30

private theorem recovered_31
    (φ : Fin m → Fin (n - 1) → ℝ) :
    (∑ i : Fin m, ∑ j : Fin (n - 1), if hi : (i : ℕ) + 1 < m then φ i j else 0) =
      ∑ i : Fin (m - 1), ∑ j : Fin (n - 1), φ (Fin.castLE (Nat.sub_le m 1) i) j := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_row_double_sum_eq_castLE_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_row_double_sum_eq_castLE_sum") (φ := φ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_row_double_sum_eq_castLE_sum") <;> assumption

#print axioms recovered_31
abbrev interior_row_double_sum_eq_castLE_sum := @recovered_31

private theorem recovered_32
    (ψ : ∀ i : Fin m, ((i : ℕ) + 1 < m) → Fin (n - 1) → ℝ) :
    (∑ i : Fin m, ∑ j : Fin (n - 1), if hi : (i : ℕ) + 1 < m then ψ i hi j else 0) =
      ∑ i : Fin (m - 1), ∑ j : Fin (n - 1),
        ψ (Fin.castLE (Nat.sub_le m 1) i) (Nat.lt_sub_iff_add_lt.mp i.isLt) j := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.dependent_interior_row_double_sum_eq_castLE_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.dependent_interior_row_double_sum_eq_castLE_sum") (ψ := ψ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.dependent_interior_row_double_sum_eq_castLE_sum") <;> assumption

#print axioms recovered_32
abbrev dependent_interior_row_double_sum_eq_castLE_sum := @recovered_32

private theorem recovered_33
    (φ : Fin (m - 1) → Fin n → ℝ) :
    (∑ i : Fin (m - 1), ∑ j : Fin n, if hj : (j : ℕ) + 1 < n then φ i j else 0) =
      ∑ i : Fin (m - 1), ∑ j : Fin (n - 1), φ i (Fin.castLE (Nat.sub_le n 1) j) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_column_double_sum_eq_castLE_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_column_double_sum_eq_castLE_sum") (φ := φ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.interior_column_double_sum_eq_castLE_sum") <;> assumption

#print axioms recovered_33
abbrev interior_column_double_sum_eq_castLE_sum := @recovered_33

private theorem recovered_34
    (lam : ℝ) (u : HorizontalSpace m n) (v : VerticalSpace m n) :
    lam *
        (∑ i : Fin m, ∑ j : Fin (n - 1),
          if hi : (i : ℕ) + 1 < m then
            Real.sqrt
              (u i j ^ (2 : ℕ) +
                v (i.castLT (Nat.lt_sub_iff_add_lt.mpr hi))
                  (Fin.castLE (Nat.sub_le n 1) j) ^ (2 : ℕ))
          else
            |u i j|) =
      (∑ i : Fin (m - 1), ∑ j : Fin (n - 1),
        (lam *
            Real.sqrt
              (u (Fin.castLE (Nat.sub_le m 1) i) j ^ (2 : ℕ) +
                v i (Fin.castLE (Nat.sub_le n 1) j) ^ (2 : ℕ)) : ℝ)) +
      ∑ i : Fin m, ∑ j : Fin (n - 1),
        if hi : (i : ℕ) + 1 < m then
          (0 : ℝ)
        else
          (lam * |u i j| : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_horizontal_regularizer_split")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_horizontal_regularizer_split") (lam := lam) (u := u) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_horizontal_regularizer_split") <;> assumption

#print axioms recovered_34
abbrev isotropic_horizontal_regularizer_split := @recovered_34

private theorem recovered_35
    (lam : ℝ) (v : VerticalSpace m n) :
    lam *
        (∑ i : Fin (m - 1), ∑ j : Fin n,
          if (j : ℕ) + 1 < n then
            (0 : ℝ)
          else
            |v i j|) =
      ∑ i : Fin (m - 1), ∑ j : Fin n,
        if (j : ℕ) + 1 < n then
          (0 : ℝ)
        else
          (lam * |v i j| : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_vertical_regularizer_split")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_vertical_regularizer_split") (lam := lam) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_vertical_regularizer_split") <;> assumption

#print axioms recovered_35
abbrev isotropic_vertical_regularizer_split := @recovered_35

private theorem recovered_36
    (p u : HorizontalSpace m n) (q v : VerticalSpace m n) :
    (∑ i : Fin m, ∑ j : Fin (n - 1),
        ((1 / 2 : ℝ) * (u i j - p i j) ^ (2 : ℕ) : ℝ)) +
      ∑ i : Fin (m - 1), ∑ j : Fin n,
        ((1 / 2 : ℝ) * (v i j - q i j) ^ (2 : ℕ) : ℝ) =
      ((∑ i : Fin (m - 1), ∑ j : Fin (n - 1),
          ((1 / 2 : ℝ) * (u (Fin.castLE (Nat.sub_le m 1) i) j -
                p (Fin.castLE (Nat.sub_le m 1) i) j) ^ (2 : ℕ) +
              (1 / 2 : ℝ) * (v i (Fin.castLE (Nat.sub_le n 1) j) -
                q i (Fin.castLE (Nat.sub_le n 1) j)) ^ (2 : ℕ) : ℝ)) +
        (∑ i : Fin m, ∑ j : Fin (n - 1),
          if hi : (i : ℕ) + 1 < m then
            (0 : ℝ)
          else
            ((1 / 2 : ℝ) * (u i j - p i j) ^ (2 : ℕ) : ℝ))) +
        (∑ i : Fin (m - 1), ∑ j : Fin n,
          if hj : (j : ℕ) + 1 < n then
            (0 : ℝ)
          else
            ((1 / 2 : ℝ) * (v i j - q i j) ^ (2 : ℕ) : ℝ)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_quadratic_block_split")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_quadratic_block_split") (p := p) (u := u) (q := q) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_quadratic_block_split") <;> assumption

#print axioms recovered_36
abbrev isotropic_quadratic_block_split := @recovered_36

private def recovered_37
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) : ℝ :=
  (∑ i : Fin (m - 1), ∑ j : Fin (n - 1),
      (lam *
          Real.sqrt
            (u (Fin.castLE (Nat.sub_le m 1) i) j ^ (2 : ℕ) +
              v i (Fin.castLE (Nat.sub_le n 1) j) ^ (2 : ℕ)) +
        (1 / 2 : ℝ) *
          (u (Fin.castLE (Nat.sub_le m 1) i) j -
              p (Fin.castLE (Nat.sub_le m 1) i) j) ^ (2 : ℕ) +
        (1 / 2 : ℝ) *
          (v i (Fin.castLE (Nat.sub_le n 1) j) -
              q i (Fin.castLE (Nat.sub_le n 1) j)) ^ (2 : ℕ) : ℝ)) +
    (∑ i : Fin m, ∑ j : Fin (n - 1),
      if hi : (i : ℕ) + 1 < m then
        (0 : ℝ)
      else
        (lam * |u i j| + (1 / 2 : ℝ) * (u i j - p i j) ^ (2 : ℕ) : ℝ)) +
    (∑ i : Fin (m - 1), ∑ j : Fin n,
      if hj : (j : ℕ) + 1 < n then
        (0 : ℝ)
      else
        (lam * |v i j| + (1 / 2 : ℝ) * (v i j - q i j) ^ (2 : ℕ) : ℝ))

/-  Helper for Proposition 12.4: in `ℝ`, the isotropic TV proximal objective already has the
canonical interior-pair plus boundary-scalar decomposition used by the source proof. -/

example : @recovered_37 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_proximal_objective_sum_rhs") := rfl
#print axioms recovered_37
abbrev isotropic_proximal_objective_sum_rhs := @recovered_37

private theorem recovered_38
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) :
    lam * two_dimensional_total_variation_isotropic_regularizer (toLp 2 (u, v)) +
        (1 / 2 : ℝ) * ‖(toLp 2 (u, v) : DualSpace m n) - toLp 2 (p, q)‖ ^ (2 : ℕ) =
      isotropic_proximal_objective_sum_rhs lam p u q v := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_proximal_objective_sum_formula_real")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_proximal_objective_sum_formula_real") (lam := lam) (p := p) (u := u) (q := q) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_proximal_objective_sum_formula_real") <;> assumption

#print axioms recovered_38
abbrev isotropic_proximal_objective_sum_formula_real := @recovered_38

private theorem recovered_39
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) :
    proximal_objective
        (fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z))
        (toLp 2 (p, q)) (toLp 2 (u, v)) =
      ((isotropic_proximal_objective_sum_rhs lam p u q v : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_proximal_objective_sum_formula")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_proximal_objective_sum_formula") (lam := lam) (p := p) (u := u) (q := q) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_proximal_objective_sum_formula") <;> assumption

#print axioms recovered_39
abbrev isotropic_proximal_objective_sum_formula := @recovered_39

private def recovered_40 (x : HorizontalSpace m n) (i : Fin m) (j : Fin (n - 1)) (a : ℝ) : HorizontalSpace m n :=
  Function.update x i (Function.update (x i) j a)

/-  Helper for Proposition 12.4: updating one vertical entry changes a double sum only at that
entry. -/

example : @recovered_40 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_update") := rfl
#print axioms recovered_40
abbrev horizontal_update := @recovered_40

private def recovered_41 (x : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin n) (a : ℝ) : VerticalSpace m n :=
  Function.update x i (Function.update (x i) j a)

/-  Helper for Proposition 12.4: a horizontal single-entry update rewrites the horizontal double
sum as the changed summand plus the unchanged remainder. -/

example : @recovered_41 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_update") := rfl
#print axioms recovered_41
abbrev vertical_update := @recovered_41

private theorem recovered_42
    (φ : Fin m → Fin (n - 1) → ℝ → ℝ)
    (x : HorizontalSpace m n) (i : Fin m) (j : Fin (n - 1)) (a : ℝ) :
    (∑ i' : Fin m, ∑ j' : Fin (n - 1),
      φ i' j' (horizontal_update x i j a i' j')) =
      φ i j a +
        Finset.sum (Finset.univ.erase j) (fun j' ↦ φ i j' (x i j')) +
        Finset.sum (Finset.univ.erase i) (fun i' ↦ ∑ j' : Fin (n - 1), φ i' j' (x i' j')) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_double_sum_update")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_double_sum_update") (φ := φ) (x := x) (i := i) (j := j) (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.horizontal_double_sum_update") <;> assumption

#print axioms recovered_42
abbrev horizontal_double_sum_update := @recovered_42

private theorem recovered_43
    (φ : Fin (m - 1) → Fin n → ℝ → ℝ)
    (x : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin n) (a : ℝ) :
    (∑ i' : Fin (m - 1), ∑ j' : Fin n,
      φ i' j' (vertical_update x i j a i' j')) =
      φ i j a +
        Finset.sum (Finset.univ.erase j) (fun j' ↦ φ i j' (x i j')) +
        Finset.sum (Finset.univ.erase i) (fun i' ↦ ∑ j' : Fin n, φ i' j' (x i' j')) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_double_sum_update")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_double_sum_update") (φ := φ) (x := x) (i := i) (j := j) (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.vertical_double_sum_update") <;> assumption

#print axioms recovered_43
abbrev vertical_double_sum_update := @recovered_43

private theorem recovered_44 {k : ℕ} (i : Fin (k - 1)) :
    (Fin.castLE (Nat.sub_le k 1) i).castLT i.isLt = i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_castLT_sub_one_eq_self")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_castLT_sub_one_eq_self") (k := k) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_castLT_sub_one_eq_self") <;> assumption

#print axioms recovered_44
abbrev castLE_castLT_sub_one_eq_self := @recovered_44

private theorem recovered_45 {k : ℕ} (i : Fin (k - 1))
    (h : (Fin.castLE (Nat.sub_le k 1) i : Fin k).1 < k - 1) :
    (Fin.castLE (Nat.sub_le k 1) i).castLT h = i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_castLT_sub_one_eq_self_of_lt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_castLT_sub_one_eq_self_of_lt") (k := k) (i := i) (h := h)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_castLT_sub_one_eq_self_of_lt") <;> assumption

#print axioms recovered_45
abbrev castLE_castLT_sub_one_eq_self_of_lt := @recovered_45

private theorem recovered_46 {k : ℕ} {i j : Fin (k - 1)} (h : i ≠ j) :
    Fin.castLE (Nat.sub_le k 1) i ≠ Fin.castLE (Nat.sub_le k 1) j := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_ne_castLE_sub_one_of_ne")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_ne_castLE_sub_one_of_ne") (k := k) (i := i) (j := j) (h := h)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_ne_castLE_sub_one_of_ne") <;> assumption

#print axioms recovered_46
abbrev castLE_ne_castLE_sub_one_of_ne := @recovered_46

private theorem recovered_47 {k : ℕ} {i : Fin (k - 1)} {i' : Fin k}
    (hi' : (i' : ℕ) + 1 < k) (h : i' ≠ Fin.castLE (Nat.sub_le k 1) i) :
    i'.castLT (Nat.lt_sub_iff_add_lt.mpr hi') ≠ i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLT_ne_of_ne_castLE_sub_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLT_ne_of_ne_castLE_sub_one") (k := k) (i := i) (i' := i') (hi' := hi') (h := h)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLT_ne_of_ne_castLE_sub_one") <;> assumption

#print axioms recovered_47
abbrev castLT_ne_of_ne_castLE_sub_one := @recovered_47

private theorem recovered_48 {k : ℕ} {i : Fin k}
    (hboundary : ¬ ((i : ℕ) + 1 < k)) (i' : Fin (k - 1)) :
    Fin.castLE (Nat.sub_le k 1) i' ≠ i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_ne_of_not_lt_last")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_ne_of_not_lt_last") (k := k) (i := i) (hboundary := hboundary) (i' := i')
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.castLE_ne_of_not_lt_last") <;> assumption

#print axioms recovered_48
abbrev castLE_ne_of_not_lt_last := @recovered_48

private theorem recovered_49
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) (i : Fin m) (j : Fin (n - 1)) (a : ℝ) :
    let remainder : ℝ :=
      Finset.sum (Finset.univ.erase j) (fun j' : Fin (n - 1) ↦
        (lam * |u i j'| + (1 / 2 : ℝ) * (u i j' - p i j') ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase i) (fun i' : Fin m ↦
        ∑ j' : Fin (n - 1),
          (lam * |u i' j'| + (1 / 2 : ℝ) * (u i' j' - p i' j') ^ (2 : ℕ) : ℝ)) +
      ∑ i' : Fin (m - 1), ∑ j' : Fin n,
        (lam * |v i' j'| + (1 / 2 : ℝ) * (v i' j' - q i' j') ^ (2 : ℕ) : ℝ)
    proximal_objective
        (fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_anisotropic_regularizer z))
        (toLp 2 (p, q)) (toLp 2 (horizontal_update u i j a, v)) =
      (((lam * |a| + (1 / 2 : ℝ) * (a - p i j) ^ (2 : ℕ) : ℝ)) : EReal) + (remainder : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_horizontal_update_objective_eq_scalar_objective_add_const")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_horizontal_update_objective_eq_scalar_objective_add_const") (lam := lam) (p := p) (u := u) (q := q) (v := v) (i := i) (j := j) (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_horizontal_update_objective_eq_scalar_objective_add_const") <;> assumption

#print axioms recovered_49
abbrev anisotropic_horizontal_update_objective_eq_scalar_objective_add_const := @recovered_49

private theorem recovered_50
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin n) (a : ℝ) :
    let remainder : ℝ :=
      (∑ i' : Fin m, ∑ j' : Fin (n - 1),
          (lam * |u i' j'| + (1 / 2 : ℝ) * (u i' j' - p i' j') ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase j) (fun j' : Fin n ↦
        (lam * |v i j'| + (1 / 2 : ℝ) * (v i j' - q i j') ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase i) (fun i' : Fin (m - 1) ↦
        ∑ j' : Fin n,
          (lam * |v i' j'| + (1 / 2 : ℝ) * (v i' j' - q i' j') ^ (2 : ℕ) : ℝ))
    proximal_objective
        (fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_anisotropic_regularizer z))
        (toLp 2 (p, q)) (toLp 2 (u, vertical_update v i j a)) =
      (((lam * |a| + (1 / 2 : ℝ) * (a - q i j) ^ (2 : ℕ) : ℝ)) : EReal) + (remainder : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_vertical_update_objective_eq_scalar_objective_add_const")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_vertical_update_objective_eq_scalar_objective_add_const") (lam := lam) (p := p) (u := u) (q := q) (v := v) (i := i) (j := j) (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.anisotropic_vertical_update_objective_eq_scalar_objective_add_const") <;> assumption

#print axioms recovered_50
abbrev anisotropic_vertical_update_objective_eq_scalar_objective_add_const := @recovered_50

private theorem recovered_51
    (lam : ℝ) (u : HorizontalSpace m n) (v : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin (n - 1)) (a b : ℝ) :
    let iu : Fin m := Fin.castLE (Nat.sub_le m 1) i
    let jv : Fin n := Fin.castLE (Nat.sub_le n 1) j
    let remainder : ℝ :=
      lam *
        (Finset.sum (Finset.univ.erase j) (fun j' : Fin (n - 1) ↦
            Real.sqrt
              (u iu j' ^ (2 : ℕ) + v i (Fin.castLE (Nat.sub_le n 1) j') ^ (2 : ℕ))) +
          Finset.sum (Finset.univ.erase iu) (fun i' : Fin m ↦
            ∑ j' : Fin (n - 1),
              if hi' : (i' : ℕ) + 1 < m then
                Real.sqrt
                  (u i' j' ^ (2 : ℕ) +
                    v (i'.castLT (Nat.lt_sub_iff_add_lt.mpr hi'))
                      (Fin.castLE (Nat.sub_le n 1) j') ^ (2 : ℕ))
              else
                |u i' j'|) +
          ∑ i' : Fin (m - 1), ∑ j' : Fin n, if (j' : ℕ) + 1 < n then (0 : ℝ) else |v i' j'|)
    lam *
        two_dimensional_total_variation_isotropic_regularizer
          (toLp 2 (horizontal_update u iu j a, vertical_update v i jv b)) =
      lam * Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ)) + remainder := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_regularizer_update_eq_sqrt_add_remainder")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_regularizer_update_eq_sqrt_add_remainder") (lam := lam) (u := u) (v := v) (i := i) (j := j) (a := a) (b := b)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_regularizer_update_eq_sqrt_add_remainder") <;> assumption

#print axioms recovered_51
abbrev isotropic_interior_regularizer_update_eq_sqrt_add_remainder := @recovered_51

def recovered_52
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) : DualSpace m n :=
  toLp 2
    ((fun i j ↦
        if hi : (i : ℕ) + 1 < m then
          two_dimensional_total_variation_isotropic_shrink_factor lam (p i j)
            (q (i.castLT (Nat.lt_sub_iff_add_lt.mpr hi)) (Fin.castLE (Nat.sub_le n 1) j)) *
            p i j
        else
          𝒯[lam] (p i j)),
      fun i j ↦
        if hj : (j : ℕ) + 1 < n then
          two_dimensional_total_variation_isotropic_shrink_factor lam
            (p (Fin.castLE (Nat.sub_le m 1) i) (j.castLT (Nat.lt_sub_iff_add_lt.mpr hj)))
            (q i j) * q i j
        else
          𝒯[lam] (q i j))

/-  The horizontal component of the isotropic proximal point has the textbook entrywise
formula. -/

example : @recovered_52 = @_root_.two_dimensional_total_variation_isotropic_prox_point := rfl
#print axioms recovered_52
abbrev two_dimensional_total_variation_isotropic_prox_point := @recovered_52

@[simp] theorem recovered_53
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) (i : Fin m) (j : Fin (n - 1)) :
    (two_dimensional_total_variation_isotropic_prox_point lam p q).fst i j =
      if hi : (i : ℕ) + 1 < m then
        two_dimensional_total_variation_isotropic_shrink_factor lam (p i j)
          (q (i.castLT (Nat.lt_sub_iff_add_lt.mpr hi)) (Fin.castLE (Nat.sub_le n 1) j)) * p i j
      else
        𝒯[lam] (p i j) := by
  first
  | exact _root_.two_dimensional_total_variation_isotropic_prox_point_fst_apply
  | exact _root_.two_dimensional_total_variation_isotropic_prox_point_fst_apply (lam := lam) (p := p) (q := q) (i := i) (j := j)
  | solve | apply _root_.two_dimensional_total_variation_isotropic_prox_point_fst_apply <;> assumption

#print axioms recovered_53
abbrev two_dimensional_total_variation_isotropic_prox_point_fst_apply := @recovered_53

@[simp] theorem recovered_54
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin n) :
    (two_dimensional_total_variation_isotropic_prox_point lam p q).snd i j =
      if hj : (j : ℕ) + 1 < n then
        two_dimensional_total_variation_isotropic_shrink_factor lam
          (p (Fin.castLE (Nat.sub_le m 1) i) (j.castLT (Nat.lt_sub_iff_add_lt.mpr hj)))
          (q i j) * q i j
      else
        𝒯[lam] (q i j) := by
  first
  | exact _root_.two_dimensional_total_variation_isotropic_prox_point_snd_apply
  | exact _root_.two_dimensional_total_variation_isotropic_prox_point_snd_apply (lam := lam) (p := p) (q := q) (i := i) (j := j)
  | solve | apply _root_.two_dimensional_total_variation_isotropic_prox_point_snd_apply <;> assumption

#print axioms recovered_54
abbrev two_dimensional_total_variation_isotropic_prox_point_snd_apply := @recovered_54

def recovered_55
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) : DualSpace m n :=
  toLp 2 (fun i j ↦ 𝒯[lam] (p i j), fun i j ↦ 𝒯[lam] (q i j))

/-  The horizontal component of the anisotropic proximal point is entrywise
soft-thresholding. -/

example : @recovered_55 = @_root_.two_dimensional_total_variation_anisotropic_prox_point := rfl
#print axioms recovered_55
abbrev two_dimensional_total_variation_anisotropic_prox_point := @recovered_55

@[simp] theorem recovered_56
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) (i : Fin m) (j : Fin (n - 1)) :
    (two_dimensional_total_variation_anisotropic_prox_point lam p q).fst i j =
      𝒯[lam] (p i j) := by
  first
  | exact _root_.two_dimensional_total_variation_anisotropic_prox_point_fst_apply
  | exact _root_.two_dimensional_total_variation_anisotropic_prox_point_fst_apply (lam := lam) (p := p) (q := q) (i := i) (j := j)
  | solve | apply _root_.two_dimensional_total_variation_anisotropic_prox_point_fst_apply <;> assumption

#print axioms recovered_56
abbrev two_dimensional_total_variation_anisotropic_prox_point_fst_apply := @recovered_56

@[simp] theorem recovered_57
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin n) :
    (two_dimensional_total_variation_anisotropic_prox_point lam p q).snd i j =
      𝒯[lam] (q i j) := by
  first
  | exact _root_.two_dimensional_total_variation_anisotropic_prox_point_snd_apply
  | exact _root_.two_dimensional_total_variation_anisotropic_prox_point_snd_apply (lam := lam) (p := p) (q := q) (i := i) (j := j)
  | solve | apply _root_.two_dimensional_total_variation_anisotropic_prox_point_snd_apply <;> assumption

#print axioms recovered_57
abbrev two_dimensional_total_variation_anisotropic_prox_point_snd_apply := @recovered_57

private theorem recovered_58
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin (n - 1)) (a b : ℝ) :
    let iu : Fin m := Fin.castLE (Nat.sub_le m 1) i
    let jv : Fin n := Fin.castLE (Nat.sub_le n 1) j
    let remainder : ℝ :=
      Finset.sum (Finset.univ.erase j) (fun j' : Fin (n - 1) ↦
        (lam *
            Real.sqrt
              (u iu j' ^ (2 : ℕ) + v i (Fin.castLE (Nat.sub_le n 1) j') ^ (2 : ℕ)) +
          (1 / 2 : ℝ) * (u iu j' - p iu j') ^ (2 : ℕ) +
          (1 / 2 : ℝ) *
            (v i (Fin.castLE (Nat.sub_le n 1) j') -
                q i (Fin.castLE (Nat.sub_le n 1) j')) ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase i) (fun i' : Fin (m - 1) ↦
        ∑ j' : Fin (n - 1),
          (lam *
              Real.sqrt
                (u (Fin.castLE (Nat.sub_le m 1) i') j' ^ (2 : ℕ) +
                  v i' (Fin.castLE (Nat.sub_le n 1) j') ^ (2 : ℕ)) +
            (1 / 2 : ℝ) *
              (u (Fin.castLE (Nat.sub_le m 1) i') j' -
                  p (Fin.castLE (Nat.sub_le m 1) i') j') ^ (2 : ℕ) +
            (1 / 2 : ℝ) *
              (v i' (Fin.castLE (Nat.sub_le n 1) j') -
                  q i' (Fin.castLE (Nat.sub_le n 1) j')) ^ (2 : ℕ) : ℝ)) +
      (∑ i' : Fin m, ∑ j' : Fin (n - 1),
        if hi' : (i' : ℕ) + 1 < m then
          (0 : ℝ)
        else
          (lam * |u i' j'| + (1 / 2 : ℝ) * (u i' j' - p i' j') ^ (2 : ℕ) : ℝ)) +
      (∑ i' : Fin (m - 1), ∑ j' : Fin n,
        if hj' : (j' : ℕ) + 1 < n then
          (0 : ℝ)
        else
          (lam * |v i' j'| + (1 / 2 : ℝ) * (v i' j' - q i' j') ^ (2 : ℕ) : ℝ))
    isotropic_proximal_objective_sum_rhs lam p (horizontal_update u iu j a) q
        (vertical_update v i jv b) =
      (lam * Real.sqrt (a ^ (2 : ℕ) + b ^ (2 : ℕ)) +
        (1 / 2 : ℝ) * (a - p iu j) ^ (2 : ℕ) +
        (1 / 2 : ℝ) * (b - q i jv) ^ (2 : ℕ)) +
        remainder := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_rhs_update_eq_pair_block_add_remainder")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_rhs_update_eq_pair_block_add_remainder") (lam := lam) (p := p) (u := u) (q := q) (v := v) (i := i) (j := j) (a := a) (b := b)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_rhs_update_eq_pair_block_add_remainder") <;> assumption

#print axioms recovered_58
abbrev isotropic_interior_rhs_update_eq_pair_block_add_remainder := @recovered_58

private theorem recovered_59
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin (n - 1)) (a b : ℝ) :
    let iu : Fin m := Fin.castLE (Nat.sub_le m 1) i
    let jv : Fin n := Fin.castLE (Nat.sub_le n 1) j
    let remainder : ℝ :=
      Finset.sum (Finset.univ.erase j) (fun j' : Fin (n - 1) ↦
        (lam *
            Real.sqrt
              (u iu j' ^ (2 : ℕ) + v i (Fin.castLE (Nat.sub_le n 1) j') ^ (2 : ℕ)) +
          (1 / 2 : ℝ) * (u iu j' - p iu j') ^ (2 : ℕ) +
          (1 / 2 : ℝ) *
            (v i (Fin.castLE (Nat.sub_le n 1) j') -
                q i (Fin.castLE (Nat.sub_le n 1) j')) ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase i) (fun i' : Fin (m - 1) ↦
        ∑ j' : Fin (n - 1),
          (lam *
              Real.sqrt
                (u (Fin.castLE (Nat.sub_le m 1) i') j' ^ (2 : ℕ) +
                  v i' (Fin.castLE (Nat.sub_le n 1) j') ^ (2 : ℕ)) +
            (1 / 2 : ℝ) *
              (u (Fin.castLE (Nat.sub_le m 1) i') j' -
                  p (Fin.castLE (Nat.sub_le m 1) i') j') ^ (2 : ℕ) +
            (1 / 2 : ℝ) *
              (v i' (Fin.castLE (Nat.sub_le n 1) j') -
                  q i' (Fin.castLE (Nat.sub_le n 1) j')) ^ (2 : ℕ) : ℝ)) +
      (∑ i' : Fin m, ∑ j' : Fin (n - 1),
        if hi' : (i' : ℕ) + 1 < m then
          (0 : ℝ)
        else
          (lam * |u i' j'| + (1 / 2 : ℝ) * (u i' j' - p i' j') ^ (2 : ℕ) : ℝ)) +
      (∑ i' : Fin (m - 1), ∑ j' : Fin n,
        if hj' : (j' : ℕ) + 1 < n then
          (0 : ℝ)
        else
          (lam * |v i' j'| + (1 / 2 : ℝ) * (v i' j' - q i' j') ^ (2 : ℕ) : ℝ))
    proximal_objective
        (fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z))
        (toLp 2 (p, q))
        (toLp 2 (horizontal_update u iu j a, vertical_update v i jv b)) =
      proximal_objective
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ↑(lam * ‖y‖))
          (toLp 2 ![p iu j, q i jv]) (toLp 2 ![a, b]) + (remainder : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_update_objective_eq_pair_objective_add_const")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_update_objective_eq_pair_objective_add_const") (lam := lam) (p := p) (u := u) (q := q) (v := v) (i := i) (j := j) (a := a) (b := b)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_interior_update_objective_eq_pair_objective_add_const") <;> assumption

#print axioms recovered_59
abbrev isotropic_interior_update_objective_eq_pair_objective_add_const := @recovered_59

private theorem recovered_60
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) (i : Fin m) (j : Fin (n - 1))
    (hboundary : ¬ ((i : ℕ) + 1 < m)) (a : ℝ) :
    let remainder : ℝ :=
      (∑ i' : Fin (m - 1), ∑ j' : Fin (n - 1),
          (lam *
              Real.sqrt
                (u (Fin.castLE (Nat.sub_le m 1) i') j' ^ (2 : ℕ) +
                  v i' (Fin.castLE (Nat.sub_le n 1) j') ^ (2 : ℕ)) +
            (1 / 2 : ℝ) *
              (u (Fin.castLE (Nat.sub_le m 1) i') j' -
                  p (Fin.castLE (Nat.sub_le m 1) i') j') ^ (2 : ℕ) +
            (1 / 2 : ℝ) *
              (v i' (Fin.castLE (Nat.sub_le n 1) j') -
                  q i' (Fin.castLE (Nat.sub_le n 1) j')) ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase j) (fun j' : Fin (n - 1) ↦
        (lam * |u i j'| + (1 / 2 : ℝ) * (u i j' - p i j') ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase i) (fun i' : Fin m ↦
        ∑ j' : Fin (n - 1),
          if hi' : (i' : ℕ) + 1 < m then
            (0 : ℝ)
          else
            (lam * |u i' j'| + (1 / 2 : ℝ) * (u i' j' - p i' j') ^ (2 : ℕ) : ℝ)) +
      (∑ i' : Fin (m - 1), ∑ j' : Fin n,
        if hj' : (j' : ℕ) + 1 < n then
          (0 : ℝ)
        else
          (lam * |v i' j'| + (1 / 2 : ℝ) * (v i' j' - q i' j') ^ (2 : ℕ) : ℝ))
    proximal_objective
        (fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z))
        (toLp 2 (p, q)) (toLp 2 (horizontal_update u i j a, v)) =
      (((lam * |a| + (1 / 2 : ℝ) * (a - p i j) ^ (2 : ℕ) : ℝ)) : EReal) +
        (remainder : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_boundary_horizontal_update_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_boundary_horizontal_update_eq") (lam := lam) (p := p) (u := u) (q := q) (v := v) (i := i) (j := j) (hboundary := hboundary) (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_boundary_horizontal_update_eq") <;> assumption

#print axioms recovered_60
abbrev isotropic_boundary_horizontal_update_objective_eq_scalar_objective_add_const := @recovered_60

private theorem recovered_61
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin n)
    (hboundary : ¬ ((j : ℕ) + 1 < n)) (a : ℝ) :
    let remainder : ℝ :=
      (∑ i' : Fin (m - 1), ∑ j' : Fin (n - 1),
          (lam *
              Real.sqrt
                (u (Fin.castLE (Nat.sub_le m 1) i') j' ^ (2 : ℕ) +
                  v i' (Fin.castLE (Nat.sub_le n 1) j') ^ (2 : ℕ)) +
            (1 / 2 : ℝ) *
              (u (Fin.castLE (Nat.sub_le m 1) i') j' -
                  p (Fin.castLE (Nat.sub_le m 1) i') j') ^ (2 : ℕ) +
            (1 / 2 : ℝ) *
              (v i' (Fin.castLE (Nat.sub_le n 1) j') -
                  q i' (Fin.castLE (Nat.sub_le n 1) j')) ^ (2 : ℕ) : ℝ)) +
      (∑ i' : Fin m, ∑ j' : Fin (n - 1),
        if hi' : (i' : ℕ) + 1 < m then
          (0 : ℝ)
        else
          (lam * |u i' j'| + (1 / 2 : ℝ) * (u i' j' - p i' j') ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase j) (fun j' : Fin n ↦
        if hj' : (j' : ℕ) + 1 < n then
          (0 : ℝ)
        else
          (lam * |v i j'| + (1 / 2 : ℝ) * (v i j' - q i j') ^ (2 : ℕ) : ℝ)) +
      Finset.sum (Finset.univ.erase i) (fun i' : Fin (m - 1) ↦
        ∑ j' : Fin n,
          if hj' : (j' : ℕ) + 1 < n then
            (0 : ℝ)
          else
            (lam * |v i' j'| + (1 / 2 : ℝ) * (v i' j' - q i' j') ^ (2 : ℕ) : ℝ))
    proximal_objective
        (fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z))
        (toLp 2 (p, q)) (toLp 2 (u, vertical_update v i j a)) =
      (((lam * |a| + (1 / 2 : ℝ) * (a - q i j) ^ (2 : ℕ) : ℝ)) : EReal) +
        (remainder : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_boundary_vertical_update_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_boundary_vertical_update_eq") (lam := lam) (p := p) (u := u) (q := q) (v := v) (i := i) (j := j) (hboundary := hboundary) (a := a)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_boundary_vertical_update_eq") <;> assumption

#print axioms recovered_61
abbrev isotropic_boundary_vertical_update_objective_eq_scalar_objective_add_const := @recovered_61

private theorem recovered_62
    (lam : ℝ) (hlam : 0 ≤ lam) (p : HorizontalSpace m n) (q : VerticalSpace m n) :
    two_dimensional_total_variation_isotropic_prox_point lam p q ∈
      prox[fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z)]
        (toLp 2 (p, q)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_prox_point_mem_proximal_mapping")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_prox_point_mem_proximal_mapping") (lam := lam) (hlam := hlam) (p := p) (q := q)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_prox_point_mem_proximal_mapping") <;> assumption

#print axioms recovered_62
abbrev isotropic_prox_point_mem_proximal_mapping := @recovered_62

private theorem recovered_63
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) (y : DualSpace m n)
    (hy : y ∈ prox[fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z)]
      (toLp 2 (p, q)))
    (i : Fin (m - 1)) (j : Fin (n - 1)) :
    toLp 2 ![y.fst (Fin.castLE (Nat.sub_le m 1) i) j, y.snd i (Fin.castLE (Nat.sub_le n 1) j)] ∈
      prox[fun z : EuclideanSpace ℝ (Fin 2) ↦ ↑(lam * ‖z‖)]
        (toLp 2 ![p (Fin.castLE (Nat.sub_le m 1) i) j, q i (Fin.castLE (Nat.sub_le n 1) j)]) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_interior_pair_prox_membership")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_interior_pair_prox_membership") (lam := lam) (p := p) (q := q) (y := y) (hy := hy) (i := i) (j := j)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_interior_pair_prox_membership") <;> assumption

#print axioms recovered_63
abbrev isotropic_global_minimizer_gives_interior_pair_prox_membership := @recovered_63

private theorem recovered_64
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) (y : DualSpace m n)
    (hy : y ∈ prox[fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z)]
      (toLp 2 (p, q)))
    (i : Fin m) (j : Fin (n - 1)) (hboundary : ¬ ((i : ℕ) + 1 < m)) :
    y.fst i j ∈ prox[absolute_value_penalty lam] (p i j) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_boundary_horizontal_prox_membership")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_boundary_horizontal_prox_membership") (lam := lam) (p := p) (q := q) (y := y) (hy := hy) (i := i) (j := j) (hboundary := hboundary)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_boundary_horizontal_prox_membership") <;> assumption

#print axioms recovered_64
abbrev isotropic_global_minimizer_gives_boundary_horizontal_prox_membership := @recovered_64

private theorem recovered_65
    (lam : ℝ) (p : HorizontalSpace m n) (q : VerticalSpace m n) (y : DualSpace m n)
    (hy : y ∈ prox[fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z)]
      (toLp 2 (p, q)))
    (i : Fin (m - 1)) (j : Fin n) (hboundary : ¬ ((j : ℕ) + 1 < n)) :
    y.snd i j ∈ prox[absolute_value_penalty lam] (q i j) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_boundary_vertical_prox_membership")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_boundary_vertical_prox_membership") (lam := lam) (p := p) (q := q) (y := y) (hy := hy) (i := i) (j := j) (hboundary := hboundary)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4.0.isotropic_global_minimizer_gives_boundary_vertical_prox_membership") <;> assumption

#print axioms recovered_65
abbrev isotropic_global_minimizer_gives_boundary_vertical_prox_membership := @recovered_65

theorem recovered_66
    (lam : ℝ) (hlam : 0 ≤ lam) (p : HorizontalSpace m n) (q : VerticalSpace m n) :
    prox[fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_isotropic_regularizer z)]
      (toLp 2 (p, q)) = {two_dimensional_total_variation_isotropic_prox_point lam p q} := by
  first
  | exact _root_.prox_two_dimensional_total_variation_isotropic_regularizer_eq_singleton
  | exact _root_.prox_two_dimensional_total_variation_isotropic_regularizer_eq_singleton (lam := lam) (hlam := hlam) (p := p) (q := q)
  | solve | apply _root_.prox_two_dimensional_total_variation_isotropic_regularizer_eq_singleton <;> assumption

#print axioms recovered_66
abbrev prox_two_dimensional_total_variation_isotropic_regularizer_eq_singleton := @recovered_66

theorem recovered_67
    (lam : ℝ) (hlam : 0 ≤ lam) (p : HorizontalSpace m n) (q : VerticalSpace m n) :
    prox[fun z : DualSpace m n ↦ ↑(lam * two_dimensional_total_variation_anisotropic_regularizer z)]
      (toLp 2 (p, q)) = {two_dimensional_total_variation_anisotropic_prox_point lam p q} := by
  first
  | exact _root_.prox_two_dimensional_total_variation_anisotropic_eq_singleton
  | exact _root_.prox_two_dimensional_total_variation_anisotropic_eq_singleton (lam := lam) (hlam := hlam) (p := p) (q := q)
  | solve | apply _root_.prox_two_dimensional_total_variation_anisotropic_eq_singleton <;> assumption

#print axioms recovered_67
abbrev prox_two_dimensional_total_variation_anisotropic_regularizer_eq_singleton := @recovered_67
end


end


end Recovery_F_a483ec73049cfc9dbe2601db
