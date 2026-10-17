import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_30dabd0093dbe4f824750cab

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped Gradient

/- Remark 5.9 is `source-facing`: the textbook fixes the concrete quadratic
`x ↦ -(1 / 2) * ‖x‖²` on `ℝ^n`. Domain sampling points to the existing owners already used in this
chapter: Chapter 4's `quadratic_affine_function` for concrete quadratics on `Fin n → ℝ`, Chapter
5's `is_l_smooth_on` for global smoothness, mathlib's `ConcaveOn` for concavity, and the ambient
gradient `∇`. The primitive data is only the quadratic itself, so the file keeps the source-facing
owner `negative_half_squared_norm` as a thin bridge to the Chapter 4 quadratic owner. The
remaining declarations are the source-facing derived views: gradient, least smoothness parameter,
concavity, tangent-plane inequality, and failure of `0`-smoothness. -/

/-  The quadratic `x ↦ -(1 / 2) * ‖x‖²` on `ℝ^n`, written as a thin source-facing alias of
Chapter 4's concrete quadratic-affine owner on `Fin n → ℝ`. -/

abbrev recovered_0 (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ quadratic_affine_function (-1) 0 0 x

/-  Evaluating `negative_half_squared_norm n` uses the Chapter 4 quadratic owner with matrix
`-1`, zero linear term, and zero constant term. -/

example : @recovered_0 = @_root_.negative_half_squared_norm := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    negative_half_squared_norm n x = quadratic_affine_function (-1) 0 0 x := by
  first
  | exact _root_.negative_half_squared_norm_apply
  | exact _root_.negative_half_squared_norm_apply (n := n) (x := x)
  | solve | apply _root_.negative_half_squared_norm_apply <;> assumption

#print axioms recovered_1
section

variable (n : ℕ)

local notation "E" => EuclideanSpace ℝ (Fin n)

/-  Helper for Remark 5.9: the source-facing quadratic `negative_half_squared_norm n` is exactly
`x ↦ (-(1 / 2 : ℝ)) * ‖x‖ ^ 2`. -/

private theorem recovered_2 (x : E) :
    negative_half_squared_norm n x = (-(1 / 2 : ℝ)) * ‖x‖ ^ 2 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.negativeHalfSquaredNorm_eq_neg_half_normSq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.negativeHalfSquaredNorm_eq_neg_half_normSq") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.negativeHalfSquaredNorm_eq_neg_half_normSq") <;> assumption

#print axioms recovered_2

private theorem recovered_3 (x : E) :
    HasGradientAt (negative_half_squared_norm n) (-x) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.hasGradientAt_negativeHalfSquaredNorm")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.hasGradientAt_negativeHalfSquaredNorm") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.hasGradientAt_negativeHalfSquaredNorm") <;> assumption

#print axioms recovered_3

theorem recovered_4 (x : E) :
    ∇ (negative_half_squared_norm n) x = -x := by
  first
  | exact _root_.gradient_negative_half_squared_norm
  | exact _root_.gradient_negative_half_squared_norm (x := x)
  | solve | apply _root_.gradient_negative_half_squared_norm <;> assumption

#print axioms recovered_4

private theorem recovered_5 :
    is_l_smooth_on (negative_half_squared_norm n) Set.univ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.negativeHalfSquaredNorm_oneSmooth")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.negativeHalfSquaredNorm_oneSmooth") <;> assumption

#print axioms recovered_5

private theorem recovered_6 (hn : 0 < n) {L : NNReal}
    (hL : is_l_smooth_on (negative_half_squared_norm n) Set.univ L) :
    1 ≤ L := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.one_le_of_negativeHalfSquaredNorm_smooth")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.one_le_of_negativeHalfSquaredNorm_smooth") (hn := hn) (L := L) (hL := hL)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.one_le_of_negativeHalfSquaredNorm_smooth") <;> assumption

#print axioms recovered_6

theorem recovered_7 (hn : 0 < n) :
    IsLeast {L : NNReal | is_l_smooth_on (negative_half_squared_norm n) Set.univ L} 1 := by
  first
  | exact _root_.negative_half_squared_norm_isLeast_smoothness_parameter
  | exact _root_.negative_half_squared_norm_isLeast_smoothness_parameter (hn := hn)
  | solve | apply _root_.negative_half_squared_norm_isLeast_smoothness_parameter <;> assumption

#print axioms recovered_7

theorem recovered_8 :
    ConcaveOn ℝ Set.univ (negative_half_squared_norm n) := by
  first
  | exact _root_.negative_half_squared_norm_concaveOn
  | solve | apply _root_.negative_half_squared_norm_concaveOn <;> assumption

#print axioms recovered_8

private theorem recovered_9 (x y : E) :
    negative_half_squared_norm n y =
      negative_half_squared_norm n x + inner ℝ (-x) (y - x) - (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.negativeHalfSquaredNorm_tangentPlane_remainder")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.negativeHalfSquaredNorm_tangentPlane_remainder") (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Remark_5_9.0.negativeHalfSquaredNorm_tangentPlane_remainder") <;> assumption

#print axioms recovered_9

theorem recovered_10 (x y : E) :
    negative_half_squared_norm n y ≤
      negative_half_squared_norm n x + inner ℝ (∇ (negative_half_squared_norm n) x) (y - x) := by
  first
  | exact _root_.negative_half_squared_norm_le_tangent_plane
  | exact _root_.negative_half_squared_norm_le_tangent_plane (x := x) (y := y)
  | solve | apply _root_.negative_half_squared_norm_le_tangent_plane <;> assumption

#print axioms recovered_10

theorem recovered_11 (hn : 0 < n) :
    ¬ is_l_smooth_on (negative_half_squared_norm n) Set.univ 0 := by
  first
  | exact _root_.negative_half_squared_norm_not_zero_smooth
  | exact _root_.negative_half_squared_norm_not_zero_smooth (hn := hn)
  | solve | apply _root_.negative_half_squared_norm_not_zero_smooth <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_30dabd0093dbe4f824750cab
