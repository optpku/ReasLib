/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.LinearImage
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks

/-!
# Linear maps on Euclidean epigraphs

A linear map on the base lifts to the space with an appended height coordinate by leaving
height fixed. The product, Euclidean, and coordinate lifts give the same images after
transport by the append equivalences. In both appended representations, the epigraph of a
precomposition is the preimage of the original epigraph under the lifted map.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

/-- The Euclidean lift of a linear map applies it to the base coordinates and preserves
the last coordinate via the scalar append equivalences. -/
@[expose] noncomputable def linearMap_prod_embedded {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin (m + 1)) :=
  LinearMap.comp (prodLinearEquiv_append (n := m)).toLinearMap
    (LinearMap.comp (linearMap_prod A) (prodLinearEquiv_append (n := n)).symm.toLinearMap)

/-- The Euclidean lift sends an appended pair to the appended image at the same height. -/
@[simp] theorem linearMap_prod_embedded_apply_append {n m : Nat}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (p : (Fin n → ℝ) × ℝ) :
    linearMap_prod_embedded A (prodLinearEquiv_append p) =
      prodLinearEquiv_append (A p.1, p.2) := by
  simp [linearMap_prod_embedded]

/-- Applying the Euclidean lift to an appended set gives the append of its product-lift image. -/
theorem image_linearMap_prod_embedded_append {n m : Nat}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (S : Set ((Fin n → ℝ) × ℝ)) :
    (prodLinearEquiv_append (n := m)) '' (linearMap_prod A '' S) =
      linearMap_prod_embedded A '' ((prodLinearEquiv_append (n := n)) '' S) := by
  rw [Set.image_image, Set.image_image]
  exact congrArg (fun f => f '' S) (funext fun p => by simp)

/-- Appending the product-lift image of a real-height epigraph agrees with applying
the Euclidean lift to the appended epigraph. -/
lemma image_linearMap_prod_embedded {n m : Nat} {h : (Fin n → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    (prodLinearEquiv_append (n := m)) ''
        ((linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → Real)) h) =
      (linearMap_prod_embedded (A := A)) ''
        ((prodLinearEquiv_append (n := n)) '' epigraph (Set.univ : Set (Fin n → Real)) h) :=
  image_linearMap_prod_embedded_append A (epigraph Set.univ h)

/-- The coordinate lift of a linear map applies it to the base and preserves
height via the coordinate append equivalences. -/
@[expose] noncomputable def linearMap_prod_coord
    {n m : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  ((prodLinearEquiv_append_coord (n := m)).toLinearMap).comp
    ((linearMap_prod A).comp ((prodLinearEquiv_append_coord (n := n)).symm.toLinearMap))

/-- The coordinate lift sends an appended pair to the appended image at the same height. -/
@[simp] theorem linearMap_prod_coord_apply_append {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (p : (Fin n → ℝ) × ℝ) :
    linearMap_prod_coord A (prodLinearEquiv_append_coord n p) =
      prodLinearEquiv_append_coord m (A p.1, p.2) := by
  simp [linearMap_prod_coord, linearMap_prod]

/-- Appending the product-lift image of a set agrees with taking the image of
the appended set under the coordinate lift. -/
lemma image_linearMap_prod_coord
    {n m : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (S : Set ((Fin n → ℝ) × ℝ)) :
    ((fun p => prodLinearEquiv_append_coord (n := m) p) '' ((linearMap_prod A) '' S)) =
      (linearMap_prod_coord A) ''
        ((fun p => prodLinearEquiv_append_coord (n := n) p) '' S) := by
  rw [Set.image_image, Set.image_image]
  exact congrArg (fun f => f '' S) (funext fun p => by simp [linearMap_prod])

/-- In appended real coordinates the epigraph of a precomposition is the
preimage of the appended epigraph under the coordinate lift. -/
lemma epigraph_preimage_linearMap_coord
    {n m : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (g : (Fin m → ℝ) → EReal) :
    ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
      epigraph (Set.univ : Set (Fin n → ℝ)) (inverseImageUnderLinearMap A g)) =
      (linearMap_prod_coord A) ⁻¹'
        ((fun p => prodLinearEquiv_append_coord (n := m) p) ''
          epigraph (Set.univ : Set (Fin m → ℝ)) g) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨x, μ⟩
    have hxle : g (A x) ≤ (μ : EReal) := by
      simpa [inverseImageUnderLinearMap] using
        (mem_epigraph_univ_iff (f := inverseImageUnderLinearMap A g)).1 hp
    refine ⟨(A x, μ), ?_, ?_⟩
    · exact (mem_epigraph_univ_iff (f := g)).2 hxle
    · simp [linearMap_prod_coord, LinearMap.comp_apply, linearMap_prod]
  · intro hz
    let p : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm z
    have hz' :
        linearMap_prod_coord A z ∈
          (fun q => prodLinearEquiv_append_coord (n := m) q) ''
            epigraph (Set.univ : Set (Fin m → ℝ)) g := by
      exact hz
    have hlin_epi : linearMap_prod A p ∈ epigraph (Set.univ : Set (Fin m → ℝ)) g := by
      rcases hz' with ⟨q, hq, hqeq⟩
      have hqeq' : q = linearMap_prod A p := by
        apply (prodLinearEquiv_append_coord (n := m)).injective
        calc
          (prodLinearEquiv_append_coord (n := m)) q
              = linearMap_prod_coord A z := hqeq
          _ = (prodLinearEquiv_append_coord (n := m)) (linearMap_prod A p) := by
                simp [p, linearMap_prod_coord, LinearMap.comp_apply]
      simpa [hqeq'] using hq
    have hp_epi : p ∈ epigraph (Set.univ : Set (Fin n → ℝ)) (inverseImageUnderLinearMap A g) := by
      rcases p with ⟨x, μ⟩
      have hAx_epi : (A x, μ) ∈ epigraph (Set.univ : Set (Fin m → ℝ)) g := by
        simpa [linearMap_prod] using hlin_epi
      have hxle : g (A x) ≤ (μ : EReal) := (mem_epigraph_univ_iff (f := g)).1 hAx_epi
      have hxle' : inverseImageUnderLinearMap A g x ≤ (μ : EReal) := by
        simpa [inverseImageUnderLinearMap] using hxle
      exact (mem_epigraph_univ_iff (f := inverseImageUnderLinearMap A g)).2 hxle'
    refine ⟨p, hp_epi, ?_⟩
    simp [p]

/-- In Euclidean coordinates the epigraph of a precomposition is the preimage
of the appended epigraph under the Euclidean lift. -/
lemma epigraph_preimage_linearMap_euclidean
    {n m : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (g : (Fin m → ℝ) → EReal) :
    ((fun p => prodLinearEquiv_append (n := n) p) ''
      epigraph (Set.univ : Set (Fin n → ℝ)) (inverseImageUnderLinearMap A g)) =
      (fun z => (linearMap_prod_embedded (A := A)) z) ⁻¹'
        ((fun p => prodLinearEquiv_append (n := m) p) ''
          epigraph (Set.univ : Set (Fin m → ℝ)) g) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with ⟨x, μ⟩
    have hxle : g (A x) ≤ (μ : EReal) := by
      simpa [inverseImageUnderLinearMap] using
        (mem_epigraph_univ_iff (f := inverseImageUnderLinearMap A g)).1 hp
    refine ⟨(A x, μ), ?_, ?_⟩
    · exact (mem_epigraph_univ_iff (f := g)).2 hxle
    · simp [linearMap_prod_embedded, LinearMap.comp_apply, linearMap_prod]
  · intro hz
    let p : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append (n := n)).symm z
    have hz' :
        (linearMap_prod_embedded (A := A)) z ∈
          (fun q => prodLinearEquiv_append (n := m) q) ''
            epigraph (Set.univ : Set (Fin m → ℝ)) g := by
      exact hz
    have hlin_epi : linearMap_prod A p ∈ epigraph (Set.univ : Set (Fin m → ℝ)) g := by
      rcases hz' with ⟨q, hq, hqeq⟩
      have hqeq' : q = linearMap_prod A p := by
        apply (prodLinearEquiv_append (n := m)).injective
        calc
          (prodLinearEquiv_append (n := m)) q = (linearMap_prod_embedded (A := A)) z := hqeq
          _ = (prodLinearEquiv_append (n := m)) (linearMap_prod A p) := by
                simp [p, linearMap_prod_embedded, LinearMap.comp_apply]
      simpa [hqeq'] using hq
    have hp_epi : p ∈ epigraph (Set.univ : Set (Fin n → ℝ)) (inverseImageUnderLinearMap A g) := by
      rcases p with ⟨x, μ⟩
      have hAx_epi : (A x, μ) ∈ epigraph (Set.univ : Set (Fin m → ℝ)) g := by
        simpa [linearMap_prod] using hlin_epi
      have hxle : g (A x) ≤ (μ : EReal) := (mem_epigraph_univ_iff (f := g)).1 hAx_epi
      exact (mem_epigraph_univ_iff (f := inverseImageUnderLinearMap A g)).2
        (by simpa [inverseImageUnderLinearMap] using hxle)
    refine ⟨p, hp_epi, ?_⟩
    simp [p]
