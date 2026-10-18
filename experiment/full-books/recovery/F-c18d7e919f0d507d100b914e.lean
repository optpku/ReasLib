import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c18d7e919f0d507d100b914e

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open WithLp (ofLp toLp)
open scoped RealInnerProductSpace
open scoped Matrix

universe u

noncomputable section

section

variable {ι : Type u} [Fintype ι]

local notation "E" => ι → ℝ

/- Proposition 5.1 is `source-facing`: it studies the quadratic-affine function from
Chapter 4 under the Chapter 5 owner predicate `is_l_smooth_on`, after transporting a finite real
product `ι → ℝ`, and hence `ℝ^n` when `ι = Fin n`, to the canonical `WithLp p` model. Domain
sampling points to the owner abstractions `quadratic_affine_function`, `is_l_smooth_on`, and the
induced matrix norm `‖A‖[p,q]` from Chapter 1. -/

/-  The quadratic-affine function `x ↦ (1 / 2) xᵀ A x + bᵀ x + c`, viewed on the canonical
`WithLp p` model of a finite real product, specializing to `ℝ^n` for `ι = Fin n`. -/

def recovered_0 (p : ENNReal) (A : Matrix ι ι ℝ) (b : E)
    (c : ℝ) : WithLp p E → ℝ :=
  quadratic_affine_function A b c ∘ ofLp

-- Proof sketch: `quadratic_affine_function_on_lp p A b c` is the Chapter 4 owner quadratic
-- precomposed with `WithLp.ofLp`, so evaluation at `x` unfolds directly to the coordinate formula
-- applied to `ofLp x`.
/-  Evaluating `quadratic_affine_function_on_lp p A b c` at `x` applies the Chapter 4
quadratic-affine function to the underlying coordinate vector `ofLp x`. -/

example : @recovered_0 = @_root_.quadratic_affine_function_on_lp := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (p : ENNReal)
    (A : Matrix ι ι ℝ) (b : E) (c : ℝ) (x : WithLp p E) :
    quadratic_affine_function_on_lp p A b c x = quadratic_affine_function A b c (ofLp x) := by
  first
  | exact _root_.quadratic_affine_function_on_lp_apply
  | exact _root_.quadratic_affine_function_on_lp_apply (p := p) (A := A) (b := b) (c := c) (x := x)
  | solve | apply _root_.quadratic_affine_function_on_lp_apply <;> assumption

#print axioms recovered_1
section

variable [DecidableEq ι]

local notation "X" => EuclideanSpace ℝ ι

-- Proof sketch: identify the `p = 2` coordinate model with `EuclideanSpace ℝ ι`; the quadratic
-- term becomes the Euclidean pairing against `A.toEuclideanLin`, and the linear term becomes the
-- standard inner product with `b`.
/-  The Chapter 5 coordinate quadratic owner at `p = 2` is the intrinsic Euclidean quadratic
`x ↦ (1 / 2) ⟪A.toEuclideanLin x, x⟫ + ⟪b, x⟫`. -/

@[simp] theorem recovered_2
    (A : Matrix ι ι ℝ) (b x : X) :
    quadratic_affine_function_on_lp (2 : ENNReal) A b.ofLp 0 x =
      (1 / 2 : ℝ) * ⟪A.toEuclideanLin x, x⟫ + ⟪b, x⟫ := by
  first
  | exact _root_.quadratic_affine_function_on_lp_two_apply_eq
  | exact _root_.quadratic_affine_function_on_lp_two_apply_eq (A := A) (b := b) (x := x)
  | solve | apply _root_.quadratic_affine_function_on_lp_two_apply_eq <;> assumption

#print axioms recovered_2
end

section

-- Proof sketch: the quadratic derivative is organized through the bounded bilinear owner
-- `dotProduct`; turning it into a continuous bilinear map lets the main proof use the standard
-- `hasFDerivAt_of_bilinear` calculus route instead of repeated coordinate expansions.
/-  Helper for Proposition 5.1: the coordinate dot product, packaged as a continuous bilinear map
on `ι → ℝ`. -/

private abbrev recovered_3 : E →L[ℝ] E →L[ℝ] ℝ :=
  ((((↑(LinearMap.toContinuousLinearMap : ((E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ))) :
      ((E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →L[ℝ] ℝ)) ∘ₗ dotProductBilin ℝ ℝ).toContinuousLinearMap)

-- Proof sketch: first differentiate the coordinate quadratic on `ι → ℝ`; bilinearity gives the
-- two raw derivative terms, and symmetry of `A` collapses them to the single functional against
-- `A *ᵥ x + b`.
/-  Helper for Proposition 5.1: the Fréchet derivative of the coordinate quadratic-affine map is
the dot-product functional with coefficient `A *ᵥ x + b`. -/

example : @recovered_3 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.dotProductContinuousBilin") := rfl
#print axioms recovered_3

private theorem recovered_4
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : E) (c : ℝ) (x : E) :
    HasFDerivAt (quadratic_affine_function A b c)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (A *ᵥ x + b))) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_coordinate_hasFDerivAt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_coordinate_hasFDerivAt") (A := A) (hA := hA) (b := b) (c := c) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_coordinate_hasFDerivAt") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : E) (c : ℝ) (x : WithLp p E) :
    HasFDerivAt (quadratic_affine_function_on_lp p A b c)
      (LinearMap.toContinuousLinearMap (lpPairingDual p (A *ᵥ ofLp x + b))) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_hasFDerivAt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_hasFDerivAt") (p := p) (A := A) (hA := hA) (b := b) (c := c) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_hasFDerivAt") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (p q : ENNReal) [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : E) (c : ℝ) (x y : WithLp p E) :
    ‖fderiv ℝ (quadratic_affine_function_on_lp p A b c) x -
        fderiv ℝ (quadratic_affine_function_on_lp p A b c) y‖ =
      ‖A.toLpLin p q (x - y)‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_fderiv_sub_norm_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_fderiv_sub_norm_eq") (p := p) (q := q) (A := A) (hA := hA) (b := b) (c := c) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_fderiv_sub_norm_eq") <;> assumption

#print axioms recovered_6
set_option maxHeartbeats 800000 in
/-  Helper for Proposition 5.1: the induced matrix norm `Real.toNNReal ‖A‖[p,q]` is a global
smoothness parameter for the quadratic-affine function on `WithLp p (ι → ℝ)`. -/

theorem recovered_7
    (p q : ENNReal) [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : E) (c : ℝ) :
    is_l_smooth_on (quadratic_affine_function_on_lp p A b c) Set.univ
      (Real.toNNReal ‖A‖[p,q]) := by
  first
  | exact _root_.quadratic_affine_function_on_lp_is_l_smooth_on_opNorm
  | exact _root_.quadratic_affine_function_on_lp_is_l_smooth_on_opNorm (p := p) (q := q) (A := A) (hA := hA) (b := b) (c := c)
  | solve | apply _root_.quadratic_affine_function_on_lp_is_l_smooth_on_opNorm <;> assumption

#print axioms recovered_7

private theorem recovered_8
    (p q : ENNReal) [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : E) (c : ℝ) {L : NNReal}
    (hL : is_l_smooth_on (quadratic_affine_function_on_lp p A b c) Set.univ L) :
    Real.toNNReal ‖A‖[p,q] ≤ L := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_opNorm_le_of_is_l_smooth_on")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_opNorm_le_of_is_l_smooth_on") (p := p) (q := q) (A := A) (hA := hA) (b := b) (c := c) (L := L) (hL := hL)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_1.0.quadratic_affine_function_on_lp_opNorm_le_of_is_l_smooth_on") <;> assumption

#print axioms recovered_8

theorem recovered_9
    (p q : ENNReal) [DecidableEq ι] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (b : E) (c : ℝ) :
    IsLeast
      {L : NNReal | is_l_smooth_on (quadratic_affine_function_on_lp p A b c) Set.univ L}
      (Real.toNNReal ‖A‖[p,q]) := by
  first
  | exact _root_.quadratic_affine_function_on_lp_opNorm_isLeast_smoothness_parameter
  | exact _root_.quadratic_affine_function_on_lp_opNorm_isLeast_smoothness_parameter (p := p) (q := q) (A := A) (hA := hA) (b := b) (c := c)
  | solve | apply _root_.quadratic_affine_function_on_lp_opNorm_isLeast_smoothness_parameter <;> assumption

#print axioms recovered_9
end

end


end


end Recovery_F_c18d7e919f0d507d100b914e
