/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yi Yuan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin
import ReasLib.Analysis.Calculus.FDerivWithin

/-!
# The chain rule within sets

For differentiable maps between finite real coordinate spaces, the product
of the two within-derivative matrices represents a within-derivative of the
composition. It equals the selected matrix when within-derivatives are
unique at the source or when all derivative witnesses of the composition
coincide. The matrix identity also holds when either factor has a zero
within-derivative witness. A one-variable result covers the right derivative
at the endpoint of a closed ray.

## References

* Terence Tao, *Analysis II*, Section 6.4.
-/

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

namespace ChainRule

/-- For within-differentiable maps `f` and `g` between finite real coordinate spaces, with
`f` mapping `E` into `F`, the selected within-derivative of `g ∘ f` is the composition of
the selected factor derivatives if all within-derivative witnesses of `g ∘ f` coincide. -/
theorem fderivWithin_of_witness_unique
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hPointCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    fderivWithin ℝ (g ∘ f) E x0 =
      (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
  exact (hasFDerivWithinAt_comp_witnesses hMaps hf hg).2.fderivWithin_of_unique
    hPointCanonicity

/-- If `f` maps `E` into `F`, both factors are within-differentiable, and all within-derivative
witnesses of `g ∘ f` coincide, its selected within-derivative matrix in the standard coordinate
bases is the outer factor's selected derivative matrix times the inner factor's. -/
theorem matrix_of_witness_unique
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hPointCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  rw [fderivWithin_of_witness_unique hMaps hf hg hPointCanonicity]
  simpa using
    (LinearMap.toMatrix_comp
      (Pi.basisFun ℝ (Fin n))
      (Pi.basisFun ℝ (Fin m))
      (Pi.basisFun ℝ (Fin p))
      (fderivWithin ℝ g F (f x0)).toLinearMap
      (fderivWithin ℝ f E x0).toLinearMap)

/-- If `f` maps `E` into `F` and both factors are within-differentiable, then `g ∘ f` is
differentiable within `E` at `x0`. If its within-derivative witnesses coincide, the selected
within-derivative matrix equals the product of the selected factor matrices. -/
theorem diff_and_matrix_of_witness_unique
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hPointCanonicity :
      ∀ L1 L2 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L1 E x0 →
        HasFDerivWithinAt (g ∘ f) L2 E x0 →
        L1 = L2) :
    DifferentiableWithinAt ℝ (g ∘ f) E x0 ∧
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
            (fderivWithin ℝ g F (f x0)).toLinearMap *
          LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
            (fderivWithin ℝ f E x0).toLinearMap := by
  exact ⟨hg.comp x0 hf hMaps, matrix_of_witness_unique hMaps hf hg hPointCanonicity⟩

/-- If `f` maps `E` into `F` and both factors are within-differentiable, a zero
within-derivative witness for either factor forces the selected derivative matrix of the
composition and the product of the selected factor matrices to agree. -/
theorem matrix_of_zero
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0))
    (hZeroDerivFG :
      HasFDerivWithinAt f (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) E x0 ∨
        HasFDerivWithinAt g (0 : (Fin m → ℝ) →L[ℝ] (Fin p → ℝ)) F (f x0)) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
        (fderivWithin ℝ (g ∘ f) E x0).toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
          (fderivWithin ℝ g F (f x0)).toLinearMap *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
          (fderivWithin ℝ f E x0).toLinearMap := by
  have hComp :
      fderivWithin ℝ (g ∘ f) E x0 =
        (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0) := by
    rcases hZeroDerivFG with hZeroDerivF | hZeroDerivG
    · have hZeroComp :
          HasFDerivWithinAt (g ∘ f) (0 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ)) E x0 := by
        simpa using hg.hasFDerivWithinAt.comp x0 hZeroDerivF hMaps
      rw [hZeroComp.fderivWithin_eq_zero, hZeroDerivF.fderivWithin_eq_zero]
      simp
    · have hZeroComp :
          HasFDerivWithinAt (g ∘ f) (0 : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ)) E x0 := by
        simpa using hZeroDerivG.comp x0 hf.hasFDerivWithinAt hMaps
      rw [hZeroComp.fderivWithin_eq_zero, hZeroDerivG.fderivWithin_eq_zero]
      simp
  rw [hComp]
  simpa using
    (LinearMap.toMatrix_comp
      (Pi.basisFun ℝ (Fin n))
      (Pi.basisFun ℝ (Fin m))
      (Pi.basisFun ℝ (Fin p))
      (fderivWithin ℝ g F (f x0)).toLinearMap
      (fderivWithin ℝ f E x0).toLinearMap)

/-- If `f` maps `E` into `F` and both factors are within-differentiable, then `g ∘ f`
is differentiable within `E` and admits a within-derivative witness whose standard coordinate
matrix is the product of the selected within-derivative matrices of `g` and `f`. -/
theorem matrix_witness
    {n m p : ℕ}
    {E : Set (Fin n → ℝ)}
    {F : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → (Fin p → ℝ)}
    {x0 : Fin n → ℝ}
    (hMaps : Set.MapsTo f E F)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (hg : DifferentiableWithinAt ℝ g F (f x0)) :
    DifferentiableWithinAt ℝ (g ∘ f) E x0 ∧
      ∃ L : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ),
        HasFDerivWithinAt (g ∘ f) L E x0 ∧
          LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin p))
              L.toLinearMap =
            LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin p))
                (fderivWithin ℝ g F (f x0)).toLinearMap *
              LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin m))
                (fderivWithin ℝ f E x0).toLinearMap := by
  refine ⟨hg.comp x0 hf hMaps,
    (fderivWithin ℝ g F (f x0)).comp (fderivWithin ℝ f E x0),
    (hasFDerivWithinAt_comp_witnesses hMaps hf hg).2, ?_⟩
  simpa using
    (LinearMap.toMatrix_comp
      (Pi.basisFun ℝ (Fin n))
      (Pi.basisFun ℝ (Fin m))
      (Pi.basisFun ℝ (Fin p))
      (fderivWithin ℝ g F (f x0)).toLinearMap
      (fderivWithin ℝ f E x0).toLinearMap)

end ChainRule

end ReasLib
