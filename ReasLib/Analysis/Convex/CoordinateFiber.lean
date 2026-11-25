module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.CoordinateUpdate
public import Mathlib.Analysis.Convex.Basic

public section

/-- The scalar coordinate fiber of a convex set through any base vector is a convex subset of
`ℝ`. -/
lemma convex_coordinateFiber
    {n : ℕ} (i0 : Fin n) (y : EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_convex : Convex ℝ U) :
    Convex ℝ {t : ℝ | coordinateReplace i0 y t ∈ U} := by
  let line : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    AffineMap.lineMap (coordinateReplace i0 y 0) (coordinateReplace i0 y 1)
  have hpre : line ⁻¹' U = {t : ℝ | coordinateReplace i0 y t ∈ U} := by
    ext t
    simp [line, EuclideanSpace.lineMap_coordinateReplace_apply]
  rw [← hpre]
  exact hU_convex.affine_preimage line

/-- The set of values attainable at any chosen coordinate of a convex set is a convex subset of
`ℝ`. -/
lemma convex_firstCoordinateSupport
    {n : ℕ} (i0 : Fin n) {U : Set (EuclideanSpace ℝ (Fin n))} (hU_convex : Convex ℝ U) :
    Convex ℝ {t : ℝ | ∃ y : EuclideanSpace ℝ (Fin n), coordinateReplace i0 y t ∈ U} := by
  intro s hs t ht a b ha hb hab
  rcases hs with ⟨y, hyU⟩
  rcases ht with ⟨z, hzU⟩
  refine ⟨a • y + b • z, ?_⟩
  rw [EuclideanSpace.coordinateReplace_smul_add]
  exact hU_convex hyU hzU ha hb hab
