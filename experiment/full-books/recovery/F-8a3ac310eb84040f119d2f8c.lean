import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8a3ac310eb84040f119d2f8c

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

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-  Helper for Proposition 5.7: the radial map underlying the derivative of
`x ↦ √(1 + ‖x‖²)`. -/

private def recovered_0 (x : E) : E :=
  (Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)))⁻¹ • x

/-  Helper for Proposition 5.7: the Fréchet derivative of `x ↦ √(1 + ‖x‖²)` is the inner-product
functional associated to `radialUnitBallMap x`. -/

example : @recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.radialUnitBallMap") := rfl
#print axioms recovered_0
abbrev radialUnitBallMap := @recovered_0

private lemma recovered_1 (x : E) :
    HasFDerivAt
      (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ (2 : ℕ)))
      ((innerSL ℝ) (radialUnitBallMap x))
      x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasFDerivAt_sqrtOneAddSqNorm")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasFDerivAt_sqrtOneAddSqNorm") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasFDerivAt_sqrtOneAddSqNorm") <;> assumption

#print axioms recovered_1

private lemma recovered_2 (x : E) :
    fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ (2 : ℕ))) x = (innerSL ℝ) (radialUnitBallMap x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.fderiv_sqrtOneAddSqNorm_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.fderiv_sqrtOneAddSqNorm_eq") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.fderiv_sqrtOneAddSqNorm_eq") <;> assumption

#print axioms recovered_2

private lemma recovered_3 (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_affineLine")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_affineLine") (x := x) (d := d) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_affineLine") <;> assumption

#print axioms recovered_3

private lemma recovered_4 (z d : E) :
    -(inner ℝ (radialUnitBallMap z) d) / Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)) ^ (2 : ℕ) =
      -(((Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)) ^ (3 : ℕ))⁻¹ : ℝ) * inner ℝ z d) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.radialLineInvCoeff_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.radialLineInvCoeff_eq") (z := z) (d := d)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.radialLineInvCoeff_eq") <;> assumption

#print axioms recovered_4

private lemma recovered_5 (x d : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (Real.sqrt (1 + ‖x + s • d‖ ^ (2 : ℕ)))⁻¹)
      (-(((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)) ^ (3 : ℕ))⁻¹ : ℝ) *
        inner ℝ (x + t • d) d))
      t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_invSqrtOneAddSqNormAlongLine")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_invSqrtOneAddSqNormAlongLine") (x := x) (d := d) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_invSqrtOneAddSqNormAlongLine") <;> assumption

#print axioms recovered_5

private lemma recovered_6 (x d : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ radialUnitBallMap (x + s • d))
      (((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹ : ℝ) • d -
        ((((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹) ^ (3 : ℕ) : ℝ) *
          inner ℝ (x + t • d) d) • (x + t • d))
      t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_radialUnitBallMapAlongLine")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_radialUnitBallMapAlongLine") (x := x) (d := d) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.hasDerivAt_radialUnitBallMapAlongLine") <;> assumption

#print axioms recovered_6

private lemma recovered_7 (x d : E) (t : ℝ) :
    ‖(((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹ : ℝ) • d -
        ((((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹) ^ (3 : ℕ) : ℝ) *
          inner ℝ (x + t • d) d) • (x + t • d))‖ ≤ ‖d‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.norm_deriv_radialUnitBallMapAlongLine_le")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.norm_deriv_radialUnitBallMapAlongLine_le") (x := x) (d := d) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.norm_deriv_radialUnitBallMapAlongLine_le") <;> assumption

#print axioms recovered_7

private lemma recovered_8 :
    LipschitzOnWith (1 : NNReal) (fun x : E ↦ radialUnitBallMap x) Set.univ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.radialUnitBallMap_lipschitzOnWith")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7.0.radialUnitBallMap_lipschitzOnWith") <;> assumption

#print axioms recovered_8

theorem recovered_9 :
    is_l_smooth_on
      (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)))
      Set.univ
      1 := by
  first
  | exact _root_.sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace
  | solve | apply _root_.sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace <;> assumption

#print axioms recovered_9
end

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-
Proposition 5.7 is `source-facing`: it records the textbook smoothness estimate for the radial
function `x ↦ √(1 + ‖x‖²)` on Euclidean `ℝ^n`. Domain sampling in the Chapter 5 neighborhood
points to `is_l_smooth_on` as the owner abstraction for the conclusion, so this file keeps the
chapter's concrete Euclidean model on the public labeled surface.
-/

-- Proof sketch: `φ` is `C²` because `contDiff_norm_sq` and `ContDiffAt.sqrt` give smoothness for
-- the everywhere-positive scalar profile `x ↦ 1 + ‖x‖²`. Apply the owner-level Hessian criterion
-- from Theorem 5.12 after specializing to the Euclidean case. The remaining pointwise estimate is
-- the explicit Hessian computation
-- `D²φ(x) = (1 + ‖x‖²)^(-1/2) I - (1 + ‖x‖²)^(-3/2) (x ⊗ x)`, whose operator norm is at most `1`.
/-  Euclidean specialization of Proposition 5.7: the function `x ↦ √(1 + ‖x‖²)` on Euclidean
`ℝ^n` is globally `1`-smooth with respect to the `l₂` norm. -/

theorem recovered_10 :
    is_l_smooth_on
      (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)))
      Set.univ
      1 := by
  first
  | exact _root_.sqrt_one_add_sq_norm_is_l_smooth
  | solve | apply _root_.sqrt_one_add_sq_norm_is_l_smooth <;> assumption

#print axioms recovered_10
end


end


end Recovery_F_8a3ac310eb84040f119d2f8c
