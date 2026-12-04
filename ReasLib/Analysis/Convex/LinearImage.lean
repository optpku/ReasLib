/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.LinearAlgebra.CoordinateProjection
import Mathlib.LinearAlgebra.Prod

/-!
# Linear images and inverse images of convex functions

The inverse image of an extended-real function is precomposition by a
linear map. Its image takes the infimum on each fiber, with value
`⊤` on an empty fiber. Both constructions preserve convexity.
The fiber formula also describes elimination of coordinates by partial
minimization. Under a linear equivalence the image is precomposition by
the inverse, and precomposition by a surjection preserves proper convexity.

The linear map lifted to the epigraph leaves the height fixed. The image
of the epigraph lies in the epigraph of the fiber infimum, and the two
coincide when the image is closed.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 5 and 9.
-/

@[expose] public section

/-- Taking the infimum of an extended-real convex function along the fibers of a real
linear map preserves convexity. The value on each empty fiber is `⊤`. -/
theorem is_convex_function_fiberInfimum_linearMap
    {E V : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid V] [Module ℝ V]
    (A : E →ₗ[ℝ] V) {h : E → EReal} (hh : is_convex_function h) :
    is_convex_function (fiberInfimum A h) := by
  let F : Set (V × ℝ) :=
    A.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) '' {p : E × ℝ | h p.1 ≤ (p.2 : EReal)}
  have hF : Convex ℝ F :=
    ((is_convex_function_iff_convex_real_epigraph h).1 hh).linear_image _
  have mem_F (y : V) (r : ℝ) : (y, r) ∈ F ↔ ∃ x, A x = y ∧ h x ≤ (r : EReal) := by
    constructor
    · rintro ⟨⟨x, t⟩, ht, hxy⟩
      change h x ≤ (t : EReal) at ht
      change (A x, t) = (y, r) at hxy
      obtain ⟨hx, rfl⟩ := Prod.mk.inj hxy
      exact ⟨x, hx, ht⟩
    · rintro ⟨x, hx, hr⟩
      exact ⟨(x, r), hr, Prod.ext hx rfl⟩
  have heq : (fun y => sInf ((fun r : ℝ => (r : EReal)) '' {r : ℝ | (y, r) ∈ F})) =
      fiberInfimum A h := by
    funext y
    apply le_antisymm
    · apply le_of_not_gt
      intro hlt
      obtain ⟨r, hr₁, hr₂⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      rw [fiberInfimum_apply] at hr₁
      obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := sInf_lt_iff.mp hr₁
      have hle : sInf ((fun t : ℝ => (t : EReal)) '' {t : ℝ | (y, t) ∈ F}) ≤
          (r : EReal) :=
        sInf_le ⟨r, (mem_F y r).2 ⟨x, hx, hz.le⟩, rfl⟩
      exact (not_lt_of_ge hle) hr₂
    · refine le_sInf ?_
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨x, hx, hle⟩ := (mem_F y r).1 hr
      exact (fiberInfimum_le_of_eq A h hx).trans hle
  rw [← heq]
  exact is_convex_function_sInf_real_fiber hF

/-- Precomposition with a linear map preserves convexity on the whole coordinate space. -/
lemma convexFunctionOn_precomp_linearMap {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    ∀ g : (Fin m → Real) → EReal,
      ConvexFunctionOn (S := (Set.univ : Set (Fin m → Real))) g →
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (fun x => g (A x)) := by
  intro g hg
  exact (convexFunctionOn_univ_iff_is_convex_function _).2
    (is_convex_function_precompose_affineMap
      ((convexFunctionOn_univ_iff_is_convex_function g).1 hg) A.toAffineMap)

/-- The infimum of a convex function over fibers of a linear map is convex on the
whole target coordinate space. -/
lemma convexFunctionOn_inf_fiber_linearMap {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    ∀ h : (Fin n → Real) → EReal,
      ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
        ConvexFunctionOn (S := (Set.univ : Set (Fin m → Real)))
          (fun y => sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x }) := by
  intro h hh
  apply (convexFunctionOn_univ_iff_is_convex_function _).2
  have heq : fiberInfimum A h =
      (fun y => sInf {z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x}) :=
    funext (fiberInfimum_apply A h)
  rw [← heq]
  exact is_convex_function_fiberInfimum_linearMap A
    ((convexFunctionOn_univ_iff_is_convex_function h).1 hh)

/-- For a linear map between real coordinate spaces, precomposition preserves convexity
of functions on the codomain, and infimum over fibers preserves convexity of functions on the
domain. -/
theorem convexFunctionOn_linearMap_precomp_and_inf {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    (∀ g : (Fin m → Real) → EReal,
      ConvexFunctionOn (S := (Set.univ : Set (Fin m → Real))) g →
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (fun x => g (A x)))
    ∧
    (∀ h : (Fin n → Real) → EReal,
      ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
        ConvexFunctionOn (S := (Set.univ : Set (Fin m → Real)))
          (fun y => sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x })) := by
  refine ⟨?_, ?_⟩
  · exact convexFunctionOn_precomp_linearMap (A := A)
  · exact convexFunctionOn_inf_fiber_linearMap (A := A)

/-- The image of an extended-real function under a linear map is its pointwise infimum over
the fibers of that map. -/
noncomputable def imageUnderLinearMap {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (h : (Fin n → Real) → EReal) : (Fin m → Real) → EReal :=
  fun y => sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x }

/-- The image under a linear map agrees with the fiber infimum. -/
theorem imageUnderLinearMap_eq_fiberInfimum {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) (h : (Fin n → Real) → EReal) :
    imageUnderLinearMap A h = fiberInfimum A h := by
  funext y
  exact (fiberInfimum_apply A h y).symm

/-- The inverse image of an extended-real function under a linear map is its precomposition
with that map. -/
def inverseImageUnderLinearMap {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (g : (Fin m → Real) → EReal) : (Fin n → Real) → EReal :=
  fun x => g (A x)

/-- Minimizing a convex function over all extensions of a prescribed coordinate prefix gives
a convex function of the prefix. -/
theorem convexFunctionOn_projection_inf {n m : Nat} (hmn : m ≤ n)
    {h : (Fin n → Real) → EReal}
    (hh : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h) :
    ConvexFunctionOn (S := (Set.univ : Set (Fin m → Real)))
      (fun y =>
        sInf { z : EReal |
          ∃ x : Fin n → Real,
            (∀ i : Fin m, x ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = y i) ∧
              z = h x }) := by
  simpa [projectionLinearMap_eq_iff] using
    (convexFunctionOn_inf_fiber_linearMap (A := projectionLinearMap hmn) h hh)

/-- The only function value on a fiber of a linear equivalence is its value at the inverse image
of the fiber point. -/
private lemma exists_eq_of_linearEquiv_fiber {n m : Nat}
    (A : (Fin n → Real) ≃ₗ[Real] (Fin m → Real))
    (h : (Fin n → Real) → EReal) :
    ∀ (y : Fin m → Real) (z : EReal),
      (∃ x : Fin n → Real, A x = y ∧ z = h x) ↔ z = h (A.symm y) := by
  intro y z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x = A.symm y := by
      calc
        x = A.symm (A x) := (A.symm_apply_apply x).symm
        _ = A.symm y := by simp [hx]
    simp [hx']
  · intro hz
    refine ⟨A.symm y, ?_, hz⟩
    simp

/-- The image of an extended-real function under a linear equivalence is its precomposition
with the inverse equivalence. -/
theorem imageUnderLinearMap_eq_inverseImage_under_symm {n m : Nat}
    (A : (Fin n → Real) ≃ₗ[Real] (Fin m → Real))
    {h : (Fin n → Real) → EReal} :
    imageUnderLinearMap A.toLinearMap h =
      inverseImageUnderLinearMap A.symm.toLinearMap h := by
  funext y
  have hset :
      { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x } = { h (A.symm y) } := by
    ext z
    constructor
    · intro hz
      have hz' := (exists_eq_of_linearEquiv_fiber (A := A) (h := h) y z).1 hz
      simpa using hz'
    · intro hz
      have hz' : z = h (A.symm y) := by simpa using hz
      exact (exists_eq_of_linearEquiv_fiber (A := A) (h := h) y z).2 hz'
  simp [imageUnderLinearMap, inverseImageUnderLinearMap, hset, sInf_singleton]
