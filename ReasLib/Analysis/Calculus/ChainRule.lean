/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace ReasLib

/-- The matrix of the within-derivative of a composition is the product of the
within-derivative matrices when the source set has unique derivatives at the point. -/
theorem toMatrix_fderivWithin_comp
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  rw [fderivWithin_comp x0 hg hf hMaps hUnique]
  simpa using
    (LinearMap.toMatrix_comp
      (Pi.basisFun ℝ (Fin n))
      (Pi.basisFun ℝ (Fin m))
      (Pi.basisFun ℝ (Fin p))
      (fderivWithin ℝ g F (f x0)).toLinearMap
      (fderivWithin ℝ f E x0).toLinearMap)

/-- A composition is differentiable within the source set, and its derivative
matrix is the product of the derivative matrices when within-derivatives are unique. -/
theorem differentiableWithinAt_and_toMatrix_fderivWithin_comp
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hUnique : UniqueDiffWithinAt ℝ E x0) :
    DifferentiableWithinAt ℝ (g ∘ f) E x0 ∧
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
            (fderivWithin ℝ g F (f x0)).toLinearMap *
          LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
            (fderivWithin ℝ f E x0).toLinearMap := by
  exact ⟨hg.comp x0 hf hMaps, toMatrix_fderivWithin_comp hMaps hf hg hUnique⟩

/-- Both the selected within-derivative of a differentiable composition and the
composition of the selected within-derivatives are within-derivative witnesses. -/
theorem hasFDerivWithinAt_comp_witnesses
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0)) :
    HasFDerivWithinAt (g ∘ f) (fderivWithin ℝ (g ∘ f) E x0) E x0 ∧
      HasFDerivWithinAt (g ∘ f)
        ((fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0)) E x0 := by
  exact ⟨(hg.comp x0 hf hMaps).hasFDerivWithinAt,
    hg.hasFDerivWithinAt.comp x0 hf.hasFDerivWithinAt hMaps⟩

/-- The right derivative of a composition at the left endpoint of a closed ray
is the product of the outer derivative and the inner right derivative. -/
theorem derivWithin_comp_right_endpoint {f g : ℝ → ℝ} {a f' g' : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici a) a) (hg : HasDerivAt g g' (f a)) :
    derivWithin (g ∘ f) (Set.Ici a) a = g' * f' :=
  (hg.comp_hasDerivWithinAt a hf).derivWithin (uniqueDiffWithinAt_Ici a)

end ReasLib
