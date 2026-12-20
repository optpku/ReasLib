/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import Mathlib.Topology.Instances.Real.Lemmas
public import ReasLib.LinearAlgebra.CoordinateProjection
import Mathlib.LinearAlgebra.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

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

/-- The epigraph of the fiber infimum is nonempty if the original epigraph is nonempty. -/
lemma nonempty_epigraph_linearMap_infimum {n m : Nat}
    {h : (Fin n → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hne : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) h)) :
    Set.Nonempty
      (epigraph (Set.univ : Set (Fin m → Real))
        (fun y => sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x })) := by
  classical
  rcases hne with ⟨⟨x, μ⟩, hx⟩
  refine ⟨(A x, μ), ?_⟩
  have hxle : h x ≤ (μ : EReal) := (mem_epigraph_univ_iff (f := h)).1 hx
  have hxmem :
      h x ∈ { z : EReal | ∃ x' : Fin n → Real, A x' = A x ∧ z = h x' } := by
    exact ⟨x, rfl, rfl⟩
  have hle :
      sInf { z : EReal | ∃ x' : Fin n → Real, A x' = A x ∧ z = h x' } ≤ h x :=
    sInf_le hxmem
  have hle' :
      sInf { z : EReal | ∃ x' : Fin n → Real, A x' = A x ∧ z = h x' } ≤ (μ : EReal) :=
    le_trans hle hxle
  exact (mem_epigraph_univ_iff
    (f := fun y => sInf { z : EReal | ∃ x' : Fin n → Real, A x' = y ∧ z = h x' })).2 hle'

/-- The lifted linear map on product spaces sending `(x, μ)` to `(A x, μ)`. -/
def linearMap_prod {n m : Nat} (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    (Fin n → Real) × Real →ₗ[Real] (Fin m → Real) × Real :=
  A.prodMap LinearMap.id

/-- The product lift applies the linear map to the base point and leaves the height fixed. -/
@[simp] theorem linearMap_prod_apply {n m : Nat}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (p : (Fin n → ℝ) × ℝ) :
    linearMap_prod A p = (A p.1, p.2) :=
  rfl

open scoped Topology

/-- Precomposition with a surjective linear map preserves proper convexity on `Set.univ`. -/
lemma properConvexFunctionOn_precomp_linearMap_surjective {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hA : Function.Surjective A)
    {f : (Fin m → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin m → Real)) f) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => f (A x)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact convexFunctionOn_precomp_linearMap (A := A) (g := f) hf.1
  · rcases hf.2.1 with ⟨⟨y, μ⟩, hy⟩
    rcases hA y with ⟨x, rfl⟩
    refine ⟨(x, μ), ?_⟩
    have hy' : f (A x) ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := f)).1 hy
    exact (mem_epigraph_univ_iff (f := fun x => f (A x))).2 hy'
  · intro x hx
    exact hf.2.2 (A x) (by simp)

/-- The image of the epigraph under the lifted linear map. -/
lemma image_epigraph_linearMap_eq {n m : Nat}
    {h : (Fin n → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    (linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → Real)) h =
      {p : (Fin m → Real) × Real |
        ∃ x : Fin n → Real, A x = p.1 ∧ h x ≤ (p.2 : EReal)} := by
  classical
  ext p
  constructor
  · rintro ⟨⟨x, μ⟩, hx, rfl⟩
    have hxle : h x ≤ (μ : EReal) := (mem_epigraph_univ_iff (f := h)).1 hx
    exact ⟨x, rfl, hxle⟩
  · rintro ⟨x, hxA, hxle⟩
    refine ⟨(x, p.2), ?_, ?_⟩
    · exact (mem_epigraph_univ_iff (f := h)).2 hxle
    · ext <;> simp [linearMap_prod, hxA]

/-- The projected epigraph is contained in the epigraph of the fiber infimum. -/
lemma image_epigraph_linearMap_subset_epigraph_infimum {n m : Nat}
    {h : (Fin n → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) :
    (linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → Real)) h ⊆
      epigraph (Set.univ : Set (Fin m → Real))
        (fun y => sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x }) := by
  intro p hp
  rw [image_epigraph_linearMap_eq A] at hp
  obtain ⟨x, hx, hle⟩ := hp
  apply (mem_epigraph_univ_iff (f := imageUnderLinearMap A h)).2
  rw [imageUnderLinearMap_eq_fiberInfimum]
  exact (fiberInfimum_le_of_eq A h hx).trans hle

/-- If the fiber infimum is not `⊤`, then the fiber is nonempty. -/
private lemma exists_preimage_of_sInf_ne_top {n m : Nat} {h : (Fin n → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) {y : Fin m → Real}
    (hy :
      sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x } ≠ (⊤ : EReal)) :
    ∃ x : Fin n → Real, A x = y := by
  classical
  by_contra hne
  have hset :
      { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x } = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hne ⟨x, hx⟩
  have htop :
      sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x } = (⊤ : EReal) := by
    simp [hset]
  exact hy htop

/-- If the fiber infimum is strictly below a real bound, there is a fiber point at or below that bound. -/
private lemma exists_preimage_of_sInf_lt {n m : Nat} {h : (Fin n → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) {y : Fin m → Real} {μ : Real}
    (hμ :
      sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x } < (μ : EReal)) :
    ∃ x : Fin n → Real, A x = y ∧ h x ≤ (μ : EReal) := by
  rcases (sInf_lt_iff).1 hμ with ⟨z, hz, hzlt⟩
  rcases hz with ⟨x, hx, rfl⟩
  exact ⟨x, hx, le_of_lt hzlt⟩

/-- Closed image of the epigraph identifies the epigraph of the fiber infimum. -/
lemma epigraph_infimum_eq_image_of_closed_image {n m : Nat}
    {h : (Fin n → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hclosed :
      IsClosed ((linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → Real)) h)) :
    epigraph (Set.univ : Set (Fin m → Real))
        (fun y => sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x }) =
      (linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → Real)) h := by
  classical
  apply Set.Subset.antisymm
  · intro p hp
    rcases p with ⟨y, μ⟩
    have hle :
        sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x } ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff
        (f := fun y => sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x })).1 hp
    have hseq :
        ∀ k : ℕ,
          (y, μ + 1 / ((k : ℝ) + 1)) ∈
            (linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → Real)) h := by
      intro k
      have hpos : 0 < (1 / ((k : ℝ) + 1)) := by
        have hden : 0 < (k : ℝ) + 1 := by nlinarith
        exact one_div_pos.2 hden
      have hμlt_real : μ < μ + 1 / ((k : ℝ) + 1) := by linarith
      have hμlt :
          (μ : EReal) < (μ + 1 / ((k : ℝ) + 1) : ℝ) :=
        (EReal.coe_lt_coe_iff).2 hμlt_real
      have hlt :
          sInf { z : EReal | ∃ x : Fin n → Real, A x = y ∧ z = h x } <
            (μ + 1 / ((k : ℝ) + 1) : ℝ) :=
        lt_of_le_of_lt hle hμlt
      obtain ⟨x, hxA, hxle⟩ := exists_preimage_of_sInf_lt (A := A) (h := h) hlt
      refine ⟨(x, μ + 1 / ((k : ℝ) + 1)), ?_, ?_⟩
      · exact (mem_epigraph_univ_iff (f := h)).2 hxle
      · ext <;> simp [linearMap_prod, hxA]
    have htend :
        Filter.Tendsto (fun k : ℕ => (y, μ + 1 / ((k : ℝ) + 1))) Filter.atTop
          (𝓝 (y, μ)) := by
      refine (Prod.tendsto_iff
        (seq := fun k : ℕ => (y, μ + 1 / ((k : ℝ) + 1)))
        (p := (y, μ))).2 ?_
      constructor
      · exact
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => y) Filter.atTop (𝓝 y))
      · have hconst :
            Filter.Tendsto (fun _ : ℕ => μ) Filter.atTop (𝓝 μ) := tendsto_const_nhds
        have hdiv :
            Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
              Filter.atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hsum := hconst.add hdiv
        simpa [add_zero] using hsum
    have hmem :
        ∀ᶠ k : ℕ in Filter.atTop,
          (y, μ + 1 / ((k : ℝ) + 1)) ∈
            (linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → Real)) h :=
      Filter.Eventually.of_forall hseq
    have hmem' :
        (y, μ) ∈ (linearMap_prod A) '' epigraph (Set.univ : Set (Fin n → Real)) h :=
      hclosed.mem_of_tendsto htend hmem
    exact hmem'
  · exact image_epigraph_linearMap_subset_epigraph_infimum (A := A)
