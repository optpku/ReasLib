import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_eccd9d68e81f572b3a42e78c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped Gradient Matrix

noncomputable section

section

variable {m : ℕ}

variable (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.PosDef)

/- Proposition 3.13 is a `bridge/view` item in the chapter calculus API. The source-facing input is
the Euclidean Fréchet derivative represented by `D`, while the weighted Hilbert-space owners are
kept internal and exposed through the reusable source-facing bridges `Matrix.HasQGradientAt` and
`Matrix.qGradient`. -/

-- Proof sketch: under the `H`-weighted inner product, the derivative functional `v ↦ dotProduct D
-- v` is exactly the Riesz image of `(H⁻¹).mulVec D`. First transfer the Euclidean `HasFDerivAt`
-- hypothesis to the equivalent `H`-weighted norm, then apply the `HasFDerivAt`/`HasGradientAt`
-- bridge in that weighted inner-product structure, where completeness is inferred from finite
-- dimensionality.
-- Semantic recall: mathlib provides `HasFDerivAt.hasGradientAt`,
-- `HasGradientAt.hasFDerivAt`, and `HasGradientAt.gradient` as the canonical bridge between
-- Fréchet derivatives and gradients.

/-  Helper for Proposition 3.13: a separate type alias lets the weighted norm coexist with the
ambient Euclidean norm on `ℝ^m`. -/

private def recovered_0 (_H : Matrix (Fin m) (Fin m) ℝ) (_hH : _H.PosDef) : Type :=
  Fin m → ℝ

/-  Helper for Proposition 3.13: the weighted alias inherits the norm induced by the positive
definite matrix. -/

example : @recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13.0.WeightedSpace") := rfl
#print axioms recovered_0
abbrev WeightedSpace := @recovered_0

private instance recovered_1
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) :
    NormedAddCommGroup (WeightedSpace Q hQ) :=
  Q.toNormedAddCommGroup hQ

/-  Helper for Proposition 3.13: the weighted alias carries the `Q`-inner product. -/

example : @recovered_1 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13.0.weightedSpaceNormedAddCommGroup") := rfl
#print axioms recovered_1

private instance recovered_2
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) :
    InnerProductSpace ℝ (WeightedSpace Q hQ) :=
  Q.toInnerProductSpace hQ.posSemidef

/-  Helper for Proposition 3.13: the weighted alias is still finite-dimensional over `ℝ`. -/

example : @recovered_2 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13.0.weightedSpaceInnerProductSpace") := rfl
#print axioms recovered_2

private instance recovered_3
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) :
    FiniteDimensional ℝ (WeightedSpace Q hQ) := by
  dsimp [WeightedSpace, recovered_0]
  infer_instance

/-  Helper for Proposition 3.13: the identity map from the `H`-weighted model of `ℝ^m` to the
ambient Euclidean model is a continuous linear equivalence. -/

example : @recovered_3 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13.0.weightedSpaceFiniteDimensional") := rfl
#print axioms recovered_3

private noncomputable abbrev recovered_4 :
    WeightedSpace H hH ≃L[ℝ] (Fin m → ℝ) :=
  { toLinearEquiv := show WeightedSpace H hH ≃ₗ[ℝ] (Fin m → ℝ) from LinearEquiv.refl ℝ _
    continuous_toFun := (show WeightedSpace H hH →ₗ[ℝ] (Fin m → ℝ) from LinearMap.id)
      |>.continuous_of_finiteDimensional
    continuous_invFun := (show (Fin m → ℝ) →ₗ[ℝ] WeightedSpace H hH from LinearMap.id)
      |>.continuous_of_finiteDimensional }


example : @recovered_4 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13.0.weightedToEuclidean") := rfl
#print axioms recovered_4
noncomputable abbrev weightedToEuclidean := @recovered_4
namespace Matrix

/-  `HasGradientAt` computed in the `Q`-inner product induced by
`Matrix.toInnerProductSpace`. -/

abbrev recovered_5 (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef)
    (f : (Fin m → ℝ) → ℝ) (g x : Fin m → ℝ) : Prop :=
  let qComplete : CompleteSpace (WeightedSpace Q hQ) := inferInstance
  @HasGradientAt ℝ (WeightedSpace Q hQ) Real.instRCLike
    (inferInstance : NormedAddCommGroup (WeightedSpace Q hQ))
    (inferInstance : InnerProductSpace ℝ (WeightedSpace Q hQ))
    qComplete
    (fun y : WeightedSpace Q hQ ↦ f y) g x

/-  The gradient of `f` at `x` computed in the `Q`-inner product induced by
`Matrix.toInnerProductSpace`. -/

example : @Matrix.recovered_5 = @_root_.Matrix.HasQGradientAt := rfl
#print axioms Matrix.recovered_5

noncomputable abbrev recovered_6 (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef)
    (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  let qComplete : CompleteSpace (WeightedSpace Q hQ) := inferInstance
  @gradient ℝ (WeightedSpace Q hQ) Real.instRCLike
    (inferInstance : NormedAddCommGroup (WeightedSpace Q hQ))
    (inferInstance : InnerProductSpace ℝ (WeightedSpace Q hQ))
    qComplete
    (fun y : WeightedSpace Q hQ ↦ f y) x


example : @Matrix.recovered_6 = @_root_.Matrix.qGradient := rfl
#print axioms Matrix.recovered_6
end Matrix

/-  Helper for Proposition 3.13: in the `H`-weighted geometry, the Riesz functional of
`(H⁻¹).mulVec D` is the Euclidean dot-product functional represented by `D`. -/

private lemma recovered_7
    (D : Fin m → ℝ) :
    let e : WeightedSpace H hH ≃L[ℝ] (Fin m → ℝ) := weightedToEuclidean H hH
    (InnerProductSpace.toDual ℝ (WeightedSpace H hH) ((H⁻¹).mulVec D) :
      StrongDual ℝ (WeightedSpace H hH)) =
        (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ D)).comp
          (e : WeightedSpace H hH →L[ℝ] (Fin m → ℝ)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13.0.weighted_toDual_inv_mulVec_eq_dotProductBilin")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13.0.weighted_toDual_inv_mulVec_eq_dotProductBilin") (D := D)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_13.0.weighted_toDual_inv_mulVec_eq_dotProductBilin") <;> assumption

#print axioms recovered_7

theorem recovered_8
    {f : (Fin m → ℝ) → ℝ} {x D : Fin m → ℝ}
    (hD : HasFDerivAt f (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ D)) x) :
    H.HasQGradientAt hH f ((H⁻¹).mulVec D) x := by
  first
  | exact _root_.hasGradientAt_inv_mulVec_of_posDef_matrix_inner
  | exact _root_.hasGradientAt_inv_mulVec_of_posDef_matrix_inner (f := f) (x := x) (D := D) (hD := hD)
  | solve | apply _root_.hasGradientAt_inv_mulVec_of_posDef_matrix_inner <;> assumption

#print axioms recovered_8

theorem recovered_9
    {f : (Fin m → ℝ) → ℝ} {x D : Fin m → ℝ}
    (hD : HasFDerivAt f (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ D)) x) :
    H.qGradient hH f x = (H⁻¹).mulVec D := by
  first
  | exact _root_.gradient_eq_inv_mulVec_of_posDef_matrix_inner
  | exact _root_.gradient_eq_inv_mulVec_of_posDef_matrix_inner (f := f) (x := x) (D := D) (hD := hD)
  | solve | apply _root_.gradient_eq_inv_mulVec_of_posDef_matrix_inner <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_eccd9d68e81f572b3a42e78c
