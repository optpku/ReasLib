import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_17
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ReasLib.MergeRecovery.PrivateAccess

open InnerProductSpace (toDual toDualMap)
open scoped BigOperators
open WithLp (ofLp toLp)

section

variable {m n : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "En" => EuclideanSpace ℝ (Fin n)

/- Proposition 3.19 is a `bridge/view` item in the chapter real-valued subdifferential API. The
core owner abstraction is `subdifferentialAt`, and the canonical vector-side bridge owner is
`innerProductSubdifferentialAt`. The affine pullback is already owned upstream by
`subdifferential_precompose_affineMap_eq`, while the source-facing `ℓ₁` subgradient set is
already packaged by `l1CoordinateSubgradientVectors` together with
`subdifferentialAt_l1_norm_eq_coordinatewise_sign_constraints`. This file exposes the book's
coordinate sign-cube description as the labeled statement and keeps the affine-chain-rule image
formula as a companion. -/

theorem source0_euclidean_subdifferentialAt_affine_l1_eq_transpose_image_subdifferentialAt_l1_norm
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x : En) :
    innerProductSubdifferentialAt
        (fun y : En ↦ ∑ i : Fin m, |(A.toEuclideanLin y + b) i|) x =
      A.transpose.toEuclideanLin ''
        innerProductSubdifferentialAt (fun y : Em ↦ ‖y‖₁) (A.toEuclideanLin x + b) := by
  let φ : En →ᵃ[ℝ] Em := A.toEuclideanLin.toAffineMap + AffineMap.const ℝ En b
  let g : Em → ℝ := fun y ↦ ‖y‖₁
  have hprecompose :
      ∂ (fun y : En ↦ (((∑ i : Fin m, |(A.toEuclideanLin y + b) i|) : ℝ) : EReal))(x) =
        A.toEuclideanLin.dualMap ''
          ∂ (fun y : Em ↦ (((‖y‖₁ : ℝ)) : EReal))(A.toEuclideanLin x + b) := by
    -- Apply the owner affine chain rule once to the residual map `y ↦ A y + b`.
    simpa [φ, g, EuclideanSpace.l1Norm_eq_sum_abs, Function.toEReal] using!
      (subdifferential_precompose_affineMap_eq
        g.toEReal φ x
        (Function.toEReal_isConvexFunction (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_19.0.l1Norm_convexOn"))
        (by
          simp [g, finite_domain, effective_domain, Function.toEReal]))
  ext z
  constructor
  · intro hz
    -- Convert the Euclidean witness to an owner-side dual witness and pull it back.
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt,
      mem_strongDualSubdifferential, hprecompose] at hz
    rcases hz with ⟨g', hg', hz'⟩
    let w : Em := (toDual ℝ Em).symm (LinearMap.toContinuousLinearMap g')
    have hw_dual : (toDualMap ℝ Em w : Module.Dual ℝ Em) = g' := by
      -- The chosen vector `w` is the Riesz representative of the owner dual witness.
      ext u
      simp [w, InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDual_symm_apply]
    have hw :
        w ∈ innerProductSubdifferentialAt (fun y : Em ↦ ‖y‖₁) (A.toEuclideanLin x + b) := by
      -- Rewrite the owner witness back to the Euclidean residual subdifferential.
      rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential]
      simpa [hw_dual] using hg'
    refine ⟨w, hw, ?_⟩
    -- Identify the pulled-back Riesz functional with the transpose image of `w`.
    apply (toDualMap ℝ En).injective
    ext u
    exact congrArg (fun ψ : Module.Dual ℝ En ↦ ψ u) <| calc
      (toDualMap ℝ En (A.transpose.toEuclideanLin w) : Module.Dual ℝ En)
          = A.toEuclideanLin.dualMap (toDualMap ℝ Em w) := by
              symm
              simpa using (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_19.0.dualMap_riesz_eq_riesz_transpose") A w
      _ = A.toEuclideanLin.dualMap g' := by rw [hw_dual]
      _ = (toDualMap ℝ En z : Module.Dual ℝ En) := hz'
  · rintro ⟨w, hw, rfl⟩
    -- Push the Euclidean residual witness to the owner side and apply the affine chain rule.
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt,
      mem_strongDualSubdifferential, hprecompose]
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential] at hw
    refine ⟨(toDualMap ℝ Em w : Module.Dual ℝ Em), hw, ?_⟩
    simpa using (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_19.0.dualMap_riesz_eq_riesz_transpose") A w

/- Helper for Proposition 3.19: unpacking the transpose image of the residual sign-cube gives the
existential coordinate form used in the labeled statement. -/
theorem source0_euclidean_subdifferentialAt_affine_l1_eq_coordinate_sign_constraints
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x : En) :
    innerProductSubdifferentialAt
        (fun y : En ↦ ∑ i : Fin m, |(A.toEuclideanLin y + b) i|) x =
      {z : En | ∃ w : Fin m → ℝ,
          z = A.transpose.toEuclideanLin (toLp 2 w) ∧
            w ∈ l1CoordinateSubgradientVectors (ofLp (A.toEuclideanLin x + b))} := by
  -- Route correction: prove the affine pullback once, then rewrite the residual owner formula.
  calc
    innerProductSubdifferentialAt
        (fun y : En ↦ ∑ i : Fin m, |(A.toEuclideanLin y + b) i|) x
        =
          A.transpose.toEuclideanLin ''
            innerProductSubdifferentialAt (fun y : Em ↦ ‖y‖₁) (A.toEuclideanLin x + b) := by
              -- The affine chain rule reduces the problem to the residual `ℓ₁` norm.
              simpa using
                source0_euclidean_subdifferentialAt_affine_l1_eq_transpose_image_subdifferentialAt_l1_norm
                  A b x
    _ =
          A.transpose.toEuclideanLin ''
            (toLp 2 '' l1CoordinateSubgradientVectors (ofLp (A.toEuclideanLin x + b))) := by
              -- Proposition 3.17 supplies the coordinatewise residual `ℓ₁` subgradient formula.
              rw [source0_subdifferentialAt_l1_norm_eq_coordinatewise_sign_constraints]
    _ =
          {z : En | ∃ w : Fin m → ℝ,
              z = A.transpose.toEuclideanLin (toLp 2 w) ∧
                w ∈ l1CoordinateSubgradientVectors (ofLp (A.toEuclideanLin x + b))} := by
              -- Unpack the nested image into the displayed existential form.
              simpa using
                (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_19.0.transposeImage_toLp_l1CoordinateSubgradientVectors_eq")
                  A (A.toEuclideanLin x + b)

-- Proof sketch: apply the affine chain rule from Theorem 3.19 to the `ℓ₁` norm
-- `z ↦ ∑ i, |z i|`, then transport the resulting pullback through the Euclidean bridge
-- `innerProductSubdifferentialAt`. Proposition 3.17 already identifies the target-side
-- subdifferential with `l1CoordinateSubgradientVectors`, so the affine formula is exactly
-- the transpose image of that canonical source-facing set.
/- Companion affine-chain-rule form: the Euclidean/vector-side subdifferential of the affine
`ℓ¹` objective is the transpose image of the canonical coordinatewise `ℓ₁`
subgradient set at the residual `A.toEuclideanLin x + b`. -/
theorem source0_euclidean_subdifferentialAt_affine_l1_eq_transpose_image_l1CoordinateSubgradientVectors
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x : En) :
    innerProductSubdifferentialAt
        (fun y : En ↦ ∑ i : Fin m, |(A.toEuclideanLin y + b) i|) x =
      A.transpose.toEuclideanLin ''
        (toLp 2 '' l1CoordinateSubgradientVectors (ofLp (A.toEuclideanLin x + b))) := by
  calc
    innerProductSubdifferentialAt
        (fun y : En ↦ ∑ i : Fin m, |(A.toEuclideanLin y + b) i|) x
        =
          A.transpose.toEuclideanLin ''
            innerProductSubdifferentialAt (fun y : Em ↦ ‖y‖₁) (A.toEuclideanLin x + b) := by
              simpa using
                source0_euclidean_subdifferentialAt_affine_l1_eq_transpose_image_subdifferentialAt_l1_norm
                  A b x
    _ =
          A.transpose.toEuclideanLin ''
            (toLp 2 '' l1CoordinateSubgradientVectors (ofLp (A.toEuclideanLin x + b))) := by
              rw [source0_subdifferentialAt_l1_norm_eq_coordinatewise_sign_constraints]

/- Companion membership form of Proposition 3.19 (1): a vector belongs to the Euclidean
subdifferential of the affine `ℓ¹` objective exactly when it is `Aᵀ w` for some coordinate
vector `w` satisfying the coordinatewise sign-or-interval constraints at the residual
`A.toEuclideanLin x + b`. -/
theorem source0_mem_euclidean_subdifferentialAt_affine_l1_iff
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x z : En) :
    z ∈ innerProductSubdifferentialAt
        (fun y : En ↦ ∑ i : Fin m, |(A.toEuclideanLin y + b) i|) x ↔
      ∃ w : Fin m → ℝ,
        z = A.transpose.toEuclideanLin (toLp 2 w) ∧
          (∀ i, (A.toEuclideanLin x + b) i ≠ 0 →
            w i = Real.sign ((A.toEuclideanLin x + b) i)) ∧
          ∀ i, (A.toEuclideanLin x + b) i = 0 → |w i| ≤ 1 := by
  rw [source0_euclidean_subdifferentialAt_affine_l1_eq_coordinate_sign_constraints]
  simp [mem_l1CoordinateSubgradientVectors_iff]

-- Proof sketch: Proposition 3.18 provides the canonical sign vector
-- `toLp 2 (sgn (fun i ↦ (A.toEuclideanLin x + b) i))` as an element of the
-- `ℓ₁` subdifferential
-- at the residual `A.toEuclideanLin x + b`. Pull that vector back through the affine chain rule
-- above; in Euclidean coordinates the pullback is represented by `A.transpose.toEuclideanLin`.
/- Proposition 3.19 (2): taking the coordinatewise sign vector from Definition 1.27, which uses
`sgn 0 = 1`, yields a concrete element of the Euclidean/vector-side subdifferential of the affine
`ℓ¹` objective, namely `Aᵀ *ᵥ sgn (fun i ↦ (A.toEuclideanLin x + b) i)`. -/
theorem source0_transpose_sgn_mem_subdifferentialAt_affine_l1
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x : En) :
    A.transpose.toEuclideanLin
        (toLp 2 (sgn (fun i ↦ (A.toEuclideanLin x + b) i))) ∈
      innerProductSubdifferentialAt
        (fun y : En ↦ ∑ i : Fin m, |(A.toEuclideanLin y + b) i|) x := by
  rw [source0_euclidean_subdifferentialAt_affine_l1_eq_coordinate_sign_constraints]
  refine ⟨sgn (fun i ↦ (A.toEuclideanLin x + b) i), rfl, ?_⟩
  simpa using
    sign_vector_mem_l1CoordinateSubgradientVectors
      (fun i ↦ (A.toEuclideanLin x + b) i)

end
