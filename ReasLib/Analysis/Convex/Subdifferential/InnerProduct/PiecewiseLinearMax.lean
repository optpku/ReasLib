/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.Coordinates
public import ReasLib.Analysis.Convex.EuclideanSubdifferentialAffineNorm
import ReasLib.Analysis.Convex.Subdifferential.Optimality

/-!
# Subgradients and minimizers of maxima of affine functions

For a nonempty finite family of affine functions, the subdifferential of their
pointwise maximum consists of convex combinations of the slopes of the active
functions. The module gives the formula in Euclidean coordinates and in the
continuous dual. A point minimizes the maximum exactly when active simplex
weights give zero weighted slope, equivalently when the weights lie in the
kernel of the transpose of the slope matrix.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

open Matrix
open WithLp (toLp ofLp)
open InnerProductSpace (toDualMap)
open scoped BigOperators

variable {m n : ℕ}

/-- The max-affine objective `x ↦ max_i (a_i^T x + b_i)` on `ℝ^n`. -/
noncomputable def piecewiseLinearMax
    (a : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  coordinatewiseMax (fun i : Fin m ↦ a i ⬝ᵥ x + b i)

/-- The max-affine objective equals the coordinatewise maximum of the affine value vector
`A y + b` in Euclidean coordinates. -/
lemma PiecewiseLinearMax.eq_affineValues
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (y : (EuclideanSpace ℝ (Fin n))) :
    piecewiseLinearMax (fun i ↦ A i) b (ofLp y) =
      coordinatewiseMax (ofLp (A.toEuclideanLin y + toLp 2 b)) := by
  -- Expand the affine value vector and compare both sides coordinatewise.
  rfl

/-- For a positive number of affine pieces, the Euclidean subdifferential of their maximum
is the image of the active simplex face under the weighted-slope map followed by `toLp 2`. -/
theorem PiecewiseLinearMax.euclidean_subdifferential
    (hm : 0 < m) (a : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) (x : (EuclideanSpace ℝ (Fin n))) :
    euclideanSubdifferentialAt
        (fun y : (EuclideanSpace ℝ (Fin n)) ↦ piecewiseLinearMax a b (ofLp y))
        x =
      toLp 2 ''
        ((fun coeff : Fin m → ℝ ↦ (∑ i : Fin m, coeff i • a i : Fin n → ℝ)) ''
          activeCoordinateFace (fun i : Fin m ↦ a i ⬝ᵥ ofLp x + b i)) := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ d =>
      let A : Matrix (Fin (d + 1)) (Fin n) ℝ := fun i j ↦ a i j
      let φ : (EuclideanSpace ℝ (Fin n)) →ᵃ[ℝ] (EuclideanSpace ℝ (Fin (d + 1))) := A.toEuclideanLin.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (toLp 2 b)
      let g : (EuclideanSpace ℝ (Fin (d + 1))) → ℝ := fun y ↦ coordinatewiseMax (ofLp y)
      let h : (EuclideanSpace ℝ (Fin n)) → EReal := fun y ↦ ((piecewiseLinearMax a b (ofLp y) : ℝ) : EReal)
      let k : (EuclideanSpace ℝ (Fin (d + 1))) → EReal := fun y ↦ ((coordinatewiseMax (ofLp y) : ℝ) : EReal)
      let coordMap : (EuclideanSpace ℝ (Fin (d + 1))) →ₗ[ℝ] Fin (d + 1) → ℝ :=
        (WithLp.linearEquiv (p := (2 : ENNReal)) (K := ℝ) (V := Fin (d + 1) → ℝ)).toLinearMap
      have hg_convexOn : ConvexOn ℝ Set.univ g := by
        -- The coordinatewise maximum is convex on coordinates, hence also after transport to `(EuclideanSpace ℝ (Fin (d + 1)))`.
        simpa [g, coordMap] using! CoordinatewiseMax.convexOn.comp_linearMap coordMap
      have hprecompose :
          ∂ h(x) = A.toEuclideanLin.dualMap '' ∂ k(A.toEuclideanLin x + toLp 2 b) := by
        have hcomp : (fun y : (EuclideanSpace ℝ (Fin n)) ↦ g (φ y)) = fun y : (EuclideanSpace ℝ (Fin n)) ↦ piecewiseLinearMax a b (ofLp y) := by
          funext y
          simpa [g, φ, A] using (PiecewiseLinearMax.eq_affineValues A b y).symm
        -- Apply the owner affine chain rule once to the coordinatewise-max model.
        simpa [h, k, hcomp, φ, g, Function.toEReal] using!
          (subdifferential_precompose_affineMap_eq
            (f := g.toEReal) (φ := φ) (x := x)
            (hconvex := Function.toEReal_isConvexFunction hg_convexOn)
            (hφx := by
              simp [g, finite_domain, effective_domain, Function.toEReal]))
      have hresidual :
          ofLp (A.toEuclideanLin x + toLp 2 b) = fun i : Fin (d + 1) ↦ a i ⬝ᵥ ofLp x + b i := by
        ext i
        rfl
      have htranspose :
          euclideanSubdifferentialAt (fun y : (EuclideanSpace ℝ (Fin n)) ↦ piecewiseLinearMax a b (ofLp y)) x =
            A.transpose.toEuclideanLin ''
              euclideanSubdifferentialAt (fun y : (EuclideanSpace ℝ (Fin (d + 1))) ↦ coordinatewiseMax (ofLp y))
                (A.toEuclideanLin x + toLp 2 b) := by
        ext z
        constructor
        · intro hz
          -- Rewrite Euclidean membership to the owner subdifferential and pull the witness back.
          rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
            mem_strongDualSubdifferential, hprecompose] at hz
          rcases hz with ⟨g', hg', hz'⟩
          let w : (EuclideanSpace ℝ (Fin (d + 1))) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm (LinearMap.toContinuousLinearMap g')
          have hw_dual : (toDualMap ℝ (EuclideanSpace ℝ (Fin (d + 1))) w : Module.Dual ℝ (EuclideanSpace ℝ (Fin (d + 1)))) = g' := by
            -- The chosen vector `w` is the Riesz representative of the owner dual witness.
            ext u
            simp [w, InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDual_symm_apply]
          have hw :
              w ∈ euclideanSubdifferentialAt (fun y : (EuclideanSpace ℝ (Fin (d + 1))) ↦ coordinatewiseMax (ofLp y))
                (A.toEuclideanLin x + toLp 2 b) := by
            -- Transport the owner witness back to the Euclidean-side subdifferential.
            rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential]
            simpa [hw_dual] using hg'
          refine ⟨w, hw, ?_⟩
          -- Identify the pulled-back Riesz functional with the transpose image of `w`.
          apply (toDualMap ℝ (EuclideanSpace ℝ (Fin n))).injective
          ext u
          exact congrArg (fun ψ : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) ↦ ψ u) <| calc
            (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) (A.transpose.toEuclideanLin w) : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))
                = A.toEuclideanLin.dualMap (toDualMap ℝ (EuclideanSpace ℝ (Fin (d + 1))) w) := by
                    symm
                    simpa using dualMap_riesz_eq_riesz_transpose A w
            _ = A.toEuclideanLin.dualMap g' := by
              rw [hw_dual]
            _ = (toDualMap ℝ (EuclideanSpace ℝ (Fin n)) z : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) := hz'
        · rintro ⟨w, hw, rfl⟩
          -- Push the Euclidean residual witness to the owner side, then apply the affine chain rule.
          rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
            mem_strongDualSubdifferential, hprecompose]
          rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
            mem_strongDualSubdifferential] at hw
          refine ⟨(toDualMap ℝ (EuclideanSpace ℝ (Fin (d + 1))) w : Module.Dual ℝ (EuclideanSpace ℝ (Fin (d + 1)))), hw, ?_⟩
          simpa using dualMap_riesz_eq_riesz_transpose A w
      -- Substitute Proposition 3.23 at the residual point and collapse the transpose image.
      rw [htranspose, euclidean_subdifferentialAt_coordinatewiseMax_eq_activeCoordinateFace
        (x := A.toEuclideanLin x + toLp 2 b), hresidual]
      rw [Set.image_image, Set.image_image]
      congr 1
      funext coeff
      simpa [A] using Matrix.transpose_apply_weights A coeff

/-- For a positive number of affine pieces, the continuous-dual subdifferential of their
maximum consists of the dot-product functionals of convex combinations of the active slopes. -/
theorem PiecewiseLinearMax.subdifferential
    (hm : 0 < m) (a : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    subdifferentialAt (piecewiseLinearMax a b) x =
      ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap) ''
        ((fun coeff : Fin m → ℝ ↦ (∑ i : Fin m, coeff i • a i : Fin n → ℝ)) ''
          activeCoordinateFace (fun i : Fin m ↦ a i ⬝ᵥ x + b i)) := by
  let τ : (EuclideanSpace ℝ (Fin n)) → StrongDual ℝ (Fin n → ℝ) :=
    EuclideanSpace.coordinateDual
  have htransport :
      subdifferentialAt (piecewiseLinearMax a b) x =
        τ ''
          euclideanSubdifferentialAt (fun y : (EuclideanSpace ℝ (Fin n)) ↦ piecewiseLinearMax a b (ofLp y))
            (toLp 2 x) := by
    -- Route correction: transport the whole subgradient predicate across `toLp 2`.
    simpa only [τ, WithLp.ofLp_toLp] using
      (EuclideanSpace.subdifferential_precompose_toLp
        (h := fun y : (EuclideanSpace ℝ (Fin n)) ↦ piecewiseLinearMax a b (ofLp y)) (x := x))
  have heuclidean :
      euclideanSubdifferentialAt (fun y : (EuclideanSpace ℝ (Fin n)) ↦ piecewiseLinearMax a b (ofLp y)) (toLp 2 x) =
        toLp 2 ''
          ((fun coeff : Fin m → ℝ ↦ (∑ i : Fin m, coeff i • a i : Fin n → ℝ)) ''
            activeCoordinateFace (fun i : Fin m ↦ a i ⬝ᵥ x + b i)) := by
    -- Rewrite the Euclidean theorem at `toLp 2 x` back to the coordinate point `x`.
    simpa [WithLp.ofLp_toLp] using
      (PiecewiseLinearMax.euclidean_subdifferential hm a b
        (toLp 2 x))
  -- Route correction: combine the generic `toLp 2` transport with the Euclidean active-face
  -- formula, then normalize the outer image map.
  simp only [htransport, heuclidean, Set.image_image, τ, EuclideanSpace.coordinateDual_toLp]

/-- For a positive number of affine pieces, a point `x` minimizes their maximum globally if
and only if there are simplex weights in the active coordinate face of the affine-value vector
`i ↦ a i ⬝ᵥ x + b i` whose weighted sum of the slope vectors is zero. -/
theorem isMinOn_piecewiseLinearMax_iff_exists_activeWeights
    (hm : 0 < m) (a : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsMinOn (piecewiseLinearMax a b) Set.univ x ↔
      ∃ weights : Fin m → ℝ,
        weights ∈ activeCoordinateFace (fun i ↦ a i ⬝ᵥ x + b i) ∧
          (∑ i, weights i • a i) = 0 := by
  rw [isMinOn_univ_iff_zero_mem_subdifferentialAt]
  rw [PiecewiseLinearMax.subdifferential hm a b x]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨weights, hweights, rfl⟩, hzero⟩
    exact ⟨weights, hweights,
      ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).map_eq_zero_iff.mp
        hzero⟩
  · rintro ⟨weights, hweights, hzero⟩
    exact ⟨∑ i, weights i • a i, ⟨weights, hweights, rfl⟩,
      ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).map_eq_zero_iff.mpr
        hzero⟩

/-- For a positive number of affine pieces with slope matrix `A`, a point `x` minimizes their
maximum globally if and only if the active coordinate face of the affine-value vector at `x`
contains simplex weights whose product with the transpose of `A` is zero. -/
theorem isMinOn_piecewiseLinearMax_matrix_iff_exists_activeWeights
    (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    IsMinOn (piecewiseLinearMax (fun i ↦ A i) b) Set.univ x ↔
      ∃ weights : Fin m → ℝ,
        weights ∈ activeCoordinateFace (fun i ↦ A i ⬝ᵥ x + b i) ∧
          Aᵀ *ᵥ weights = 0 := by
  rw [isMinOn_piecewiseLinearMax_iff_exists_activeWeights hm (fun i ↦ A i) b x]
  constructor
  · rintro ⟨weights, hweights, hsum⟩
    refine ⟨weights, hweights, ?_⟩
    simpa [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum] using hsum
  · rintro ⟨weights, hweights, hmul⟩
    refine ⟨weights, hweights, ?_⟩
    simpa [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum] using hmul
