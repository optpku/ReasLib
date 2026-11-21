module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Convex.EuclideanSubdifferentialNorm
public import ReasLib.Analysis.Convex.SubdifferentialAffine

@[expose] public section

section

open InnerProductSpace
open Metric

variable {m n : ℕ}

-- Local declaration justification (source-local notation): preserve the source API's concise dimension-dependent Euclidean-space binders.
local notation "Em" => EuclideanSpace ℝ (Fin m)
-- Local declaration justification (source-local notation): preserve the source API's concise dimension-dependent Euclidean-space binders.
local notation "En" => EuclideanSpace ℝ (Fin n)

/-- Pulling back a Riesz functional along a Euclidean matrix map yields the Riesz functional of the transpose image. -/
lemma dualMap_riesz_eq_riesz_transpose
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Em) :
    (A.toEuclideanLin.dualMap (toDualMap ℝ Em y) : Module.Dual ℝ En) =
      toDualMap ℝ En (A.transpose.toEuclideanLin y) := by
  -- Compare the two dual functionals pointwise and rewrite the pairing through the adjoint.
  ext x
  have hAdj : A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  simpa [LinearMap.dualMap_apply, InnerProductSpace.toDualMap_apply_apply, hAdj] using
    (A.toEuclideanLin.adjoint_inner_left x y).symm

/-- Pulling back the Euclidean norm subdifferential along the affine map `y ↦ A y + b` gives the
vector-form chain-rule description `Aᵀ ∂‖·‖(A x + b)`. -/
theorem Euclidean.subdifferentialAt_affine_norm_eq_transpose_image
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x : En) :
    euclideanSubdifferentialAt (fun y ↦ ‖A.toEuclideanLin y + b‖) x =
      A.transpose.toEuclideanLin ''
        euclideanSubdifferentialAt (fun z : Em ↦ ‖z‖) (A.toEuclideanLin x + b) := by
  let φ : En →ᵃ[ℝ] Em := A.toEuclideanLin.toAffineMap + AffineMap.const ℝ En b
  let g : Em → ℝ := fun y ↦ ‖y‖
  have hg_convexOn : ConvexOn ℝ Set.univ g := by
    -- The residual Euclidean norm is the ambient norm, so convexity is immediate.
    simpa [g] using (convexOn_univ_norm : ConvexOn ℝ Set.univ fun y : Em ↦ ‖y‖)
  have hprecompose :
      ∂ (fun y : En ↦ ((‖A.toEuclideanLin y + b‖ : ℝ) : EReal))(x) =
        A.toEuclideanLin.dualMap ''
          ∂ (fun y : Em ↦ ((‖y‖ : ℝ) : EReal))(A.toEuclideanLin x + b) := by
    -- Apply the affine chain rule exactly once at the residual affine map `φ`.
    simpa [φ, g, Function.toEReal] using!
      (subdifferential_precompose_affineMap_eq
        (f := g.toEReal) (φ := φ) (x := x)
        (hconvex := Function.toEReal_isConvexFunction hg_convexOn)
        (hφx := by
          simp [g, finite_domain, effective_domain, Function.toEReal]))
  ext z
  constructor
  · intro hz
    -- Rewrite Euclidean membership to the owner subdifferential and pull the witness back.
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
      mem_strongDualSubdifferential, hprecompose] at hz
    rcases hz with ⟨g', hg', hz'⟩
    let w : Em := (InnerProductSpace.toDual ℝ Em).symm (LinearMap.toContinuousLinearMap g')
    have hw_dual : (toDualMap ℝ Em w : Module.Dual ℝ Em) = g' := by
      -- The chosen vector `w` is exactly the Riesz representative of the owner dual witness.
      ext u
      simp [w, InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDual_symm_apply]
    have hw :
        w ∈ euclideanSubdifferentialAt (fun y : Em ↦ ‖y‖) (A.toEuclideanLin x + b) := by
      -- Transport the owner witness back to the Euclidean-side subdifferential.
      rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential]
      simpa [hw_dual] using hg'
    refine ⟨w, hw, ?_⟩
    -- Identify the pulled-back Riesz functional with the transpose image of `w`.
    apply (toDualMap ℝ En).injective
    ext u
    exact congrArg (fun φ : Module.Dual ℝ En ↦ φ u) <| calc
      (toDualMap ℝ En (A.transpose.toEuclideanLin w) : Module.Dual ℝ En)
          = A.toEuclideanLin.dualMap (toDualMap ℝ Em w) := by
              symm
              simpa using dualMap_riesz_eq_riesz_transpose A w
      _ = A.toEuclideanLin.dualMap g' := by rw [hw_dual]
      _ = (toDualMap ℝ En z : Module.Dual ℝ En) := hz'
  · rintro ⟨w, hw, rfl⟩
    -- Push the Euclidean residual witness to the owner side, then apply the affine chain rule.
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
      mem_strongDualSubdifferential, hprecompose]
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt,
      mem_strongDualSubdifferential] at hw
    refine ⟨(toDualMap ℝ Em w : Module.Dual ℝ Em), hw, ?_⟩
    simpa using dualMap_riesz_eq_riesz_transpose A w

-- Proof sketch: first rewrite the affine subdifferential through the transpose-image formula
-- above. Then specialize Proposition 3.15 at the residual vector `A.toEuclideanLin x + b`; the
-- zero case gives the transpose image of the closed unit ball, and the nonzero case gives the
-- transpose of the singleton containing the normalized residual.
/-- The Euclidean subdifferential of an affine norm is the transpose image of the residual norm subdifferential, with explicit zero and nonzero cases. -/
theorem euclidean_subdifferentialAt_affine_l2_norm_eq_piecewise
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x : En) :
    euclideanSubdifferentialAt (fun y ↦ ‖A.toEuclideanLin y + b‖) x =
      if A.toEuclideanLin x + b = 0 then
        A.transpose.toEuclideanLin '' closedBall (0 : Em) 1
      else
        {A.transpose.toEuclideanLin
          (‖A.toEuclideanLin x + b‖⁻¹ • (A.toEuclideanLin x + b))} := by
  -- Rewrite once by the affine chain rule result, then specialize the residual-side formula.
  rw [Euclidean.subdifferentialAt_affine_norm_eq_transpose_image]
  by_cases h : A.toEuclideanLin x + b = 0
  · simp [h, euclidean_subdifferentialAt_l2_norm_zero_eq_closedBall]
  · simp [h,
      euclidean_subdifferentialAt_l2_norm_eq_singleton_of_ne_zero
        (x := A.toEuclideanLin x + b) h]

/-- If the affine residual vanishes, the subdifferential is the transpose image of the closed unit ball. -/
@[simp] theorem euclidean_subdifferentialAt_affine_l2_norm_eq_image_closedBall_of_eq_zero
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x : En)
    (h : A.toEuclideanLin x + b = 0) :
    euclideanSubdifferentialAt (fun y ↦ ‖A.toEuclideanLin y + b‖) x =
      A.transpose.toEuclideanLin '' closedBall (0 : Em) 1 := by
  simpa [h] using
    (euclidean_subdifferentialAt_affine_l2_norm_eq_piecewise A b x)

/-- For a nonzero affine residual, the subdifferential is the singleton containing its normalized transpose image. -/
theorem euclidean_subdifferentialAt_affine_l2_norm_eq_singleton_of_ne_zero
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Em) (x : En)
    (h : A.toEuclideanLin x + b ≠ 0) :
    euclideanSubdifferentialAt (fun y ↦ ‖A.toEuclideanLin y + b‖) x =
      {A.transpose.toEuclideanLin
        (‖A.toEuclideanLin x + b‖⁻¹ • (A.toEuclideanLin x + b))} := by
  simpa [h] using
    (euclidean_subdifferentialAt_affine_l2_norm_eq_piecewise A b x)


end
