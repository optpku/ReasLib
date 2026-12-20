/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.LinearMap
public import ReasLib.Analysis.Convex.EuclideanEpigraph.LinearImage
public import ReasLib.Analysis.Convex.Polyhedral.Function

/-!
# Linear images and preimages of polyhedral convex functions

Taking the infimum over each fiber of a linear map preserves polyhedral
convexity. The epigraph of the resulting function is the closed image
of the original epigraph under the height-preserving lift of the map.
Every finite fiber infimum is attained.

Precomposition with a linear map also preserves polyhedral convexity,
using the preimage of the epigraph under the same lift.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

public section

/-- The image of the epigraph of a polyhedral convex function under the
height-preserving lift of a linear map is closed. -/
lemma IsPolyhedralConvexFunction.isClosed_image_epigraph
    {n m : ℕ} {f : (Fin n → ℝ) → EReal} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hfpoly : IsPolyhedralConvexFunction n f) :
    IsClosed ((linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  have hdomain : IsPolyhedralConvexSet (n + 1)
      ((fun p => prodLinearEquiv_append_coord n p) '' epigraph Set.univ f) := hfpoly.2
  have hpoly := hdomain.linear_image (linearMap_prod_coord A)
  have hclosed := hpoly.closed_finite_faces.1
  let e := (prodLinearEquiv_append_coord m).toAffineEquiv.toHomeomorphOfFiniteDimensional
  apply e.isClosed_image.1
  change IsClosed ((fun p => prodLinearEquiv_append_coord m p) ''
    (linearMap_prod A '' epigraph Set.univ f))
  rw [image_linearMap_prod_coord]
  exact hclosed

/-- In appended real coordinates the epigraph of the fiber infimum of a polyhedral
convex function is the image of the appended epigraph under the coordinate lift. -/
lemma IsPolyhedralConvexFunction.epigraph_linearImage_coord
    {n m : ℕ} {f : (Fin n → ℝ) → EReal} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hfpoly : IsPolyhedralConvexFunction n f) :
    ((fun p => prodLinearEquiv_append_coord (n := m) p) ''
      epigraph (Set.univ : Set (Fin m → ℝ)) (imageUnderLinearMap A f)) =
      (linearMap_prod_coord A) ''
        ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  have h : epigraph Set.univ (imageUnderLinearMap A f) =
      linearMap_prod A '' epigraph Set.univ f :=
    epigraph_infimum_eq_image_of_closed_image A
      (IsPolyhedralConvexFunction.isClosed_image_epigraph A hfpoly)
  rw [h]
  exact image_linearMap_prod_coord A _

/-- In Euclidean coordinates the epigraph of the fiber infimum of a polyhedral
convex function is the image of the appended epigraph under the Euclidean lift. -/
lemma IsPolyhedralConvexFunction.epigraph_linearImage_euclidean
    {n m : ℕ} {f : (Fin n → ℝ) → EReal} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hfpoly : IsPolyhedralConvexFunction n f) :
    ((fun p => prodLinearEquiv_append (n := m) p) ''
      epigraph (Set.univ : Set (Fin m → ℝ)) (imageUnderLinearMap A f)) =
      (fun z => (linearMap_prod_embedded (A := A)) z) ''
        ((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  have h : epigraph Set.univ (imageUnderLinearMap A f) =
      linearMap_prod A '' epigraph Set.univ f :=
    epigraph_infimum_eq_image_of_closed_image A
      (IsPolyhedralConvexFunction.isClosed_image_epigraph A hfpoly)
  rw [h]
  exact image_linearMap_prod_embedded A

/-- If the fiber infimum of a polyhedral convex function over a linear fiber
is real, some point of that fiber attains it. -/
lemma IsPolyhedralConvexFunction.exists_fiber_minimizer
    {n m : ℕ} {f : (Fin n → ℝ) → EReal} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hfpoly : IsPolyhedralConvexFunction n f) :
    ∀ y : Fin m → ℝ,
      (∃ r : ℝ, imageUnderLinearMap A f y = (r : EReal)) →
        ∃ x : Fin n → ℝ, A x = y ∧ imageUnderLinearMap A f y = f x := by
  intro y hyfinite
  rcases hyfinite with ⟨r, hr⟩
  have himage_closed :
      IsClosed ((linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → ℝ)) f) :=
    IsPolyhedralConvexFunction.isClosed_image_epigraph A hfpoly
  have hEq_epi :
      epigraph (Set.univ : Set (Fin m → ℝ)) (imageUnderLinearMap A f) =
        (linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → ℝ)) f := by
    exact epigraph_infimum_eq_image_of_closed_image (A := A) (h := f) himage_closed
  have hmem_epi :
      (y, r) ∈ epigraph (Set.univ : Set (Fin m → ℝ)) (imageUnderLinearMap A f) := by
    refine (mem_epigraph_univ_iff (f := imageUnderLinearMap A f)).2 ?_
    simp [hr]
  have hmem_image :
      (y, r) ∈ (linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → ℝ)) f := by
    simpa [hEq_epi] using hmem_epi
  have hx_exists :
      ∃ x : Fin n → ℝ, A x = y ∧ f x ≤ (r : EReal) := by
    rw [image_epigraph_linearMap_eq (A := A) (h := f)] at hmem_image
    exact hmem_image
  rcases hx_exists with ⟨x, hxA, hxle⟩
  have hsInf_le_fx : imageUnderLinearMap A f y ≤ f x := by
    have hxmem :
        f x ∈ {z : EReal | ∃ x' : Fin n → ℝ, A x' = y ∧ z = f x'} := by
      exact ⟨x, hxA, rfl⟩
    simpa [imageUnderLinearMap] using (sInf_le hxmem)
  have hfx_le_image : f x ≤ imageUnderLinearMap A f y := by
    simpa [hr] using hxle
  exact ⟨x, hxA, le_antisymm hsInf_le_fx hfx_le_image⟩

/-- The fiber infimum of a polyhedral convex function under a linear map
is polyhedral convex. -/
lemma IsPolyhedralConvexFunction.linear_image
    {n m : ℕ} {f : (Fin n → ℝ) → EReal} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hfpoly : IsPolyhedralConvexFunction n f) :
    IsPolyhedralConvexFunction m (imageUnderLinearMap A f) := by
  refine ⟨convexFunctionOn_inf_fiber_linearMap A f hfpoly.1, ?_⟩
  change IsPolyhedralConvexSet (m + 1)
    ((fun p => prodLinearEquiv_append_coord m p) '' epigraph Set.univ (imageUnderLinearMap A f))
  rw [IsPolyhedralConvexFunction.epigraph_linearImage_coord A hfpoly]
  have hdomain : IsPolyhedralConvexSet (n + 1)
      ((fun p => prodLinearEquiv_append_coord n p) '' epigraph Set.univ f) := hfpoly.2
  exact hdomain.linear_image (linearMap_prod_coord A)

/-- Precomposing a polyhedral convex function with a linear map yields a
polyhedral convex function. -/
lemma IsPolyhedralConvexFunction.linear_preimage
    {n m : ℕ} {g : (Fin m → ℝ) → EReal} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hgpoly : IsPolyhedralConvexFunction m g) :
    IsPolyhedralConvexFunction n (inverseImageUnderLinearMap A g) := by
  refine ⟨convexFunctionOn_precomp_linearMap A g hgpoly.1, ?_⟩
  change IsPolyhedralConvexSet (n + 1)
    ((fun p => prodLinearEquiv_append_coord n p) '' epigraph Set.univ (inverseImageUnderLinearMap A g))
  rw [epigraph_preimage_linearMap_coord A g]
  have htarget : IsPolyhedralConvexSet (m + 1)
      ((fun p => prodLinearEquiv_append_coord m p) '' epigraph Set.univ g) := hgpoly.2
  exact htarget.linear_preimage (linearMap_prod_coord A)

/-- Fiber infima and precomposition under a linear map preserve polyhedral
convexity. At each point with real fiber infimum, the infimum is attained. -/
theorem polyhedralFunction_linearImage_preimage
    (n m : ℕ) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    (∀ f : (Fin n → ℝ) → EReal,
      IsPolyhedralConvexFunction n f →
        IsPolyhedralConvexFunction m (imageUnderLinearMap A f) ∧
          (∀ y : Fin m → ℝ,
            (∃ r : ℝ, imageUnderLinearMap A f y = (r : EReal)) →
              ∃ x : Fin n → ℝ, A x = y ∧ imageUnderLinearMap A f y = f x)) ∧
    (∀ g : (Fin m → ℝ) → EReal,
      IsPolyhedralConvexFunction m g →
        IsPolyhedralConvexFunction n (inverseImageUnderLinearMap A g)) := by
  exact ⟨fun _ hf => ⟨IsPolyhedralConvexFunction.linear_image A hf,
    IsPolyhedralConvexFunction.exists_fiber_minimizer A hf⟩,
    fun _ hg => IsPolyhedralConvexFunction.linear_preimage A hg⟩
