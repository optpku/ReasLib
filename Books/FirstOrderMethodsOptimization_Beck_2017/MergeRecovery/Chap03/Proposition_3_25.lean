import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_44
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_25
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_23
import ReasLib.MergeRecovery.PrivateAccess

open Matrix
open WithLp (toLp ofLp)
open InnerProductSpace (toDualMap)
open scoped BigOperators

section

variable {m n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Em" => EuclideanSpace ℝ (Fin m)

/- Proposition 3.25 is `source-facing` in the Chapter 3 finite-max subdifferential calculus. Its
core owners are already upstream: Proposition 3.23 supplies the max/active-face data
`coordinatewiseMax`, `activeCoordinateFace`, and the Euclidean/dual bridges
`innerProductSubdifferentialAt`, `toLp`, and `toDualMap`. The only primitive data here are the
affine slopes `a` and offsets `b`, so the public API is organized around the source-facing
max-affine objective `piecewiseLinearMax` rather than a separate packaging layer. -/

-- Semantic recall note: `lean_leansearch` returned only generic simplex/convex-combination APIs,
-- not a reusable max-affine subdifferential theorem, so this item stays chapter-local.

-- Proof sketch: apply the finite max rule for subdifferentials to the affine family
-- `x ↦ a i ⬝ᵥ x + b i`. Each affine function has singleton Euclidean/vector-side
-- subdifferential given by the slope vector `a i`, transported into `E` through `toLp`.
-- The Euclidean subdifferential of the maximum is therefore the image of the chapter-owned active
-- face `activeCoordinateFace (fun i ↦ a i ⬝ᵥ x + b i)` under the barycentric slope map
-- `λ ↦ ∑ i, λ i • a i`, viewed in `E` through `toLp`.
/- The max-affine objective `x ↦ max_i (a_i^T x + b_i)` on `ℝ^n`. -/
theorem source0_euclidean_subdifferentialAt_piecewiseLinearMax_eq_image_activeCoordinateFace
    (hm : 0 < m) (a : Fin m → (Fin n → ℝ)) (b : Fin m → ℝ) (x : E) :
    innerProductSubdifferentialAt
        (fun y : E ↦ piecewiseLinearMax a b (ofLp y))
        x =
      toLp 2 ''
        ((fun coeff : Fin m → ℝ ↦ (∑ i : Fin m, coeff i • a i : Fin n → ℝ)) ''
          activeCoordinateFace (fun i : Fin m ↦ a i ⬝ᵥ ofLp x + b i)) := by
  let A : Matrix (Fin m) (Fin n) ℝ := fun i j ↦ a i j
  let φ : E →ᵃ[ℝ] Em := A.toEuclideanLin.toAffineMap + AffineMap.const ℝ E (toLp 2 b)
  let g : Em → ℝ := fun y ↦ coordinatewiseMax (ofLp y)
  let h : E → EReal := fun y ↦ ((piecewiseLinearMax a b (ofLp y) : ℝ) : EReal)
  let k : Em → EReal := fun y ↦ ((coordinatewiseMax (ofLp y) : ℝ) : EReal)
  let coordMap : Em →ₗ[ℝ] Fin m → ℝ :=
    (WithLp.linearEquiv (p := (2 : ENNReal)) (K := ℝ) (V := Fin m → ℝ)).toLinearMap
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hg_convexOn : ConvexOn ℝ Set.univ g := by
    -- The coordinatewise maximum is convex on coordinates, hence also after transport to `Em`.
    simpa [g, coordMap] using! coordinatewiseMax_convexOn.comp_linearMap coordMap
  have hprecompose :
      ∂ h(x) = A.toEuclideanLin.dualMap '' ∂ k(A.toEuclideanLin x + toLp 2 b) := by
    have hcomp : (fun y : E ↦ g (φ y)) = fun y : E ↦ piecewiseLinearMax a b (ofLp y) := by
      funext y
      simpa [g, φ, A] using (piecewiseLinearMax_eq_coordinatewiseMax_affineValues A b y).symm
    -- Apply the owner affine chain rule once to the coordinatewise-max model.
    simpa [h, k, hcomp, φ, g, Function.toEReal] using!
      (subdifferential_precompose_affineMap_eq
        (f := g.toEReal) (φ := φ) (x := x)
        (hconvex := Function.toEReal_isConvexFunction hg_convexOn)
        (hφx := by
          simp [g, finite_domain, effective_domain, Function.toEReal]))
  have hresidual :
      ofLp (A.toEuclideanLin x + toLp 2 b) = fun i : Fin m ↦ a i ⬝ᵥ ofLp x + b i := by
    ext i
    rfl
  have htranspose :
      innerProductSubdifferentialAt (fun y : E ↦ piecewiseLinearMax a b (ofLp y)) x =
        A.transpose.toEuclideanLin ''
          innerProductSubdifferentialAt (fun y : Em ↦ coordinatewiseMax (ofLp y))
            (A.toEuclideanLin x + toLp 2 b) := by
    ext z
    constructor
    · intro hz
      -- Rewrite Euclidean membership to the owner subdifferential and pull the witness back.
      rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt,
        mem_strongDualSubdifferential, hprecompose] at hz
      rcases hz with ⟨g', hg', hz'⟩
      let w : Em := (InnerProductSpace.toDual ℝ Em).symm (LinearMap.toContinuousLinearMap g')
      have hw_dual : (toDualMap ℝ Em w : Module.Dual ℝ Em) = g' := by
        -- The chosen vector `w` is the Riesz representative of the owner dual witness.
        ext u
        simp [w, InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDual_symm_apply]
      have hw :
          w ∈ innerProductSubdifferentialAt (fun y : Em ↦ coordinatewiseMax (ofLp y))
            (A.toEuclideanLin x + toLp 2 b) := by
        -- Transport the owner witness back to the Euclidean-side subdifferential.
        rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential]
        simpa [hw_dual] using hg'
      refine ⟨w, hw, ?_⟩
      -- Identify the pulled-back Riesz functional with the transpose image of `w`.
      apply (toDualMap ℝ E).injective
      ext u
      exact congrArg (fun ψ : Module.Dual ℝ E ↦ ψ u) <| calc
        (toDualMap ℝ E (A.transpose.toEuclideanLin w) : Module.Dual ℝ E)
            = A.toEuclideanLin.dualMap (toDualMap ℝ Em w) := by
                symm
                simpa using (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_25.0.dualMap_riesz_eq_riesz_transpose") A w
        _ = A.toEuclideanLin.dualMap g' := by
          rw [hw_dual]
        _ = (toDualMap ℝ E z : Module.Dual ℝ E) := hz'
    · rintro ⟨w, hw, rfl⟩
      -- Push the Euclidean residual witness to the owner side, then apply the affine chain rule.
      rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt,
        mem_strongDualSubdifferential, hprecompose]
      rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt,
        mem_strongDualSubdifferential] at hw
      refine ⟨(toDualMap ℝ Em w : Module.Dual ℝ Em), hw, ?_⟩
      simpa using (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_25.0.dualMap_riesz_eq_riesz_transpose") A w
  -- Substitute Proposition 3.23 at the residual point and collapse the transpose image.
  rw [htranspose, source0_euclidean_subdifferentialAt_coordinatewiseMax_eq_activeCoordinateFace
    (x := A.toEuclideanLin x + toLp 2 b), hresidual]
  rw [Set.image_image, Set.image_image]
  congr 1
  funext coeff
  simpa [A] using transposeSlopeMatrix_apply_weights A coeff

/- Helper for Proposition 3.25: evaluating the coordinate-space dual image of a Euclidean vector
`z` on a coordinate vector `y` agrees with evaluating the Euclidean Riesz functional of `z` on
`toLp 2 y`. -/
lemma source0_subdifferentialAt_precompose_toLp_eq_image_euclideanSubdifferentialAt
    (h : E → ℝ) (x : Fin n → ℝ) :
    subdifferentialAt (fun y : Fin n → ℝ ↦ h (toLp 2 y)) x =
      (fun z : E ↦ ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap) (ofLp z)) ''
        innerProductSubdifferentialAt h (toLp 2 x) := by
  ext g
  constructor
  · intro hg
    rw [subdifferentialAt, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff] at hg
    let z : E :=
      toLp 2 ((((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap).symm g) :
        Fin n → ℝ)
    have hg_eq :
        ((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap) (ofLp z) = g := by
      -- The chosen `z` is defined by applying the inverse coordinate-dual equivalence to `g`.
      ext y
      simp [z]
    refine ⟨z, ?_, hg_eq⟩
    -- Pull the coordinate-space subgradient inequality back to the Euclidean model via `ofLp`.
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
      mem_subdifferential, is_subgradient_at_coe_iff]
    intro u
    have hu : h (toLp 2 (ofLp u)) ≥ h (toLp 2 x) + g (ofLp u - x) := hg (ofLp u)
    have hpair :
        g (ofLp u - x) = (toDualMap ℝ E z) (u - toLp 2 x) := by
      rw [← hg_eq]
      calc
        (((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap) (ofLp z)) (ofLp u - x)
            = (toDualMap ℝ E z) (toLp 2 (ofLp u - x)) :=
              coordinateStrongDualOfEuclidean_apply z (ofLp u - x)
        _ = (toDualMap ℝ E z) (u - toLp 2 x) := by
            rfl
    have hu' : h u ≥ h (toLp 2 x) + g (ofLp u - x) := by
      simpa using hu
    simpa [hpair] using hu'
  · rintro ⟨z, hz, rfl⟩
    -- Push the Euclidean subgradient inequality forward along `toLp 2`.
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
      mem_subdifferential, is_subgradient_at_coe_iff] at hz
    rw [subdifferentialAt, mem_strongDualSubdifferential, mem_subdifferential,
      is_subgradient_at_coe_iff]
    intro y
    have hy : h (toLp 2 y) ≥ h (toLp 2 x) + (toDualMap ℝ E z) (toLp 2 y - toLp 2 x) :=
      hz (toLp 2 y)
    have hpair :
        (((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap) (ofLp z)) (y - x) =
          (toDualMap ℝ E z) (toLp 2 y - toLp 2 x) := by
      calc
        (((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap) (ofLp z)) (y - x)
            = (toDualMap ℝ E z) (toLp 2 (y - x)) :=
              coordinateStrongDualOfEuclidean_apply z (y - x)
        _ = (toDualMap ℝ E z) (toLp 2 y - toLp 2 x) := by
            rfl
    have hy' :
        h (toLp 2 y) ≥ h (toLp 2 x) +
          (((dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap) (ofLp z))
            (y - x) := by
      rw [hpair]
      exact hy
    simpa using hy'

/- Helper for Proposition 3.25: transporting a coordinate slope vector through `toLp 2` and then
the coordinate dual identification agrees with applying the dual identification directly to that
coordinate vector. -/
end
