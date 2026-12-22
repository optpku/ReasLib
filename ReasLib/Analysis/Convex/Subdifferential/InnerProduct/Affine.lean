/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang,
  ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Convex.SubdifferentialAffine

/-!
# Affine precomposition of Euclidean subdifferentials

For a globally convex real-valued function `g` on Euclidean space, the
subdifferential of `y ↦ g (A y + b)` at `x` is the image under `Aᵀ` of the
subdifferential of `g` at `A x + b`. The Riesz map identifies dual pullback
along `A` with multiplication by its transpose.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

public section

open InnerProductSpace (toDualMap)

variable {m n : ℕ}

/-- Pulling back a Riesz functional along a Euclidean matrix map yields the Riesz functional
of the transpose image. -/
lemma dualMap_riesz_eq_riesz_transpose
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (A.toEuclideanLin.dualMap (toDualMap ℝ (EuclideanSpace ℝ (Fin m)) y) :
      Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) =
      toDualMap ℝ (EuclideanSpace ℝ (Fin n)) (A.transpose.toEuclideanLin y) := by
  -- Compare the two dual functionals pointwise and rewrite the pairing through the adjoint.
  ext x
  have hAdj : A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  simpa [LinearMap.dualMap_apply, InnerProductSpace.toDualMap_apply_apply, hAdj] using
    (A.toEuclideanLin.adjoint_inner_left x y).symm

/-- For a globally convex real-valued function `g` on Euclidean space, the subdifferential
of `y ↦ g (A y + b)` at `x` is the image under `Aᵀ` of the subdifferential of `g`
at the affine residual `A x + b`. -/
theorem Euclidean.subdifferentialAt_affine_eq_transpose_image
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg_convexOn : ConvexOn ℝ Set.univ g) :
    euclideanSubdifferentialAt (fun y ↦ g (A.toEuclideanLin y + b)) x =
      A.transpose.toEuclideanLin '' euclideanSubdifferentialAt g (A.toEuclideanLin x + b) := by
  let φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) b
  have hprecompose :
      ∂ (fun y : EuclideanSpace ℝ (Fin n) ↦ (g (A.toEuclideanLin y + b) : EReal))(x) =
        A.toEuclideanLin.dualMap ''
          ∂ (fun y : EuclideanSpace ℝ (Fin m) ↦ (g y : EReal))(A.toEuclideanLin x + b) := by
    -- Apply the affine chain rule exactly once at the residual affine map `φ`.
    simpa [φ, Function.toEReal] using!
      (subdifferential_precompose_affineMap_eq
        (f := g.toEReal) (φ := φ) (x := x)
        (hconvex := Function.toEReal_isConvexFunction hg_convexOn)
        (hφx := by
          simp [finite_domain, effective_domain, Function.toEReal]))
  ext z
  constructor
  · intro hz
    -- Rewrite Euclidean membership to the owner subdifferential and pull the witness back.
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
      mem_strongDualSubdifferential, hprecompose] at hz
    rcases hz with ⟨g', hg', hz'⟩
    let w : EuclideanSpace ℝ (Fin m) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (LinearMap.toContinuousLinearMap g')
    have hw_dual :
        (toDualMap ℝ (EuclideanSpace ℝ (Fin m)) w : Module.Dual ℝ (EuclideanSpace ℝ (Fin m))) =
          g' := by
      -- The chosen vector `w` is exactly the Riesz representative of the owner dual witness.
      ext u
      simp [w, InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDual_symm_apply]
    have hw :
        w ∈ euclideanSubdifferentialAt g (A.toEuclideanLin x + b) := by
      -- Transport the owner witness back to the Euclidean-side subdifferential.
      rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential]
      simpa [hw_dual] using hg'
    refine ⟨w, hw, ?_⟩
    -- Identify the pulled-back Riesz functional with the transpose image of `w`.
    apply (toDualMap ℝ (EuclideanSpace ℝ (Fin n))).injective
    ext u
    exact congrArg (fun φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) ↦ φ u) <| calc
      (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) (A.transpose.toEuclideanLin w) :
          Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))
          = A.toEuclideanLin.dualMap (toDualMap ℝ (EuclideanSpace ℝ (Fin m)) w) := by
              symm
              exact dualMap_riesz_eq_riesz_transpose A w
      _ = A.toEuclideanLin.dualMap g' := by rw [hw_dual]
      _ = (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) := hz'
  · rintro ⟨w, hw, rfl⟩
    -- Push the Euclidean residual witness to the owner side, then apply the affine chain rule.
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
      mem_strongDualSubdifferential, hprecompose]
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
      mem_strongDualSubdifferential] at hw
    refine ⟨(toDualMap ℝ (EuclideanSpace ℝ (Fin m)) w : Module.Dual ℝ (EuclideanSpace ℝ (Fin m))), hw, ?_⟩
    exact dualMap_riesz_eq_riesz_transpose A w
