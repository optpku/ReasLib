/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Extreme points and extreme subsets

An extreme point lies on no open segment with distinct endpoints in the set. A convex
subset is extreme when it contains every closed segment whose endpoints lie in the ambient
set and whose interior meets the subset. Extreme subsets are preserved by affine preimages
and injective affine images. The module also describes finite families that list every
extreme point exactly once and proves that the endpoint of a half-line is extreme.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 8.3.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 18.
-/

public section

namespace Set

/-- A point of a set in a module over a linearly ordered field is extreme exactly when it lies
in no open segment with distinct endpoints in the set. -/
theorem mem_extremePoints_iff_no_openSegment
    {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {s : Set E} {x : E} (hx : x ∈ s) :
    x ∈ s.extremePoints 𝕜 ↔
      ¬ ∃ y ∈ s, ∃ z ∈ s, y ≠ z ∧ x ∈ openSegment 𝕜 y z := by
  constructor
  · rintro hxext ⟨y, hy, z, hz, hne, hseg⟩
    obtain ⟨hy_eq, hz_eq⟩ := (mem_extremePoints.mp hxext).2 y hy z hz hseg
    exact hne (hy_eq.trans hz_eq.symm)
  · intro hno
    refine mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩
    intro y hy z hz hseg
    by_cases hyz : y = z
    · simpa only [hyz, openSegment_same, mem_singleton_iff, eq_comm] using hseg
    · exact (hno ⟨y, hy, z, hz, hyz, hseg⟩).elim

end Set

/-- Both endpoints of an open segment in the ambient set belong to an extreme subset
if the segment contains a point of that subset. -/
theorem IsExtreme.mem_endpoints_of_mem_openSegment
    {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {A B : Set E} (h : IsExtreme 𝕜 A B) {x y z : E}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) (hseg : z ∈ openSegment 𝕜 x y) :
    x ∈ B ∧ y ∈ B :=
  ⟨h.left_mem_of_mem_openSegment hx hy hz hseg, h.right_mem_of_mem_openSegment hx hy hz hseg⟩

/-- A convex subset is extreme exactly when it contains each closed segment whose
endpoints lie in the ambient set and whose open segment meets the subset. -/
theorem Convex.isExtreme_iff_segment_subset
    {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [ZeroLEOneClass 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {A B : Set E} (hB : Convex 𝕜 B) :
    IsExtreme 𝕜 A B ↔ B ⊆ A ∧
      ∀ ⦃x y z⦄, x ∈ A → y ∈ A → z ∈ B → z ∈ openSegment 𝕜 x y → segment 𝕜 x y ⊆ B := by
  constructor
  · intro h
    refine ⟨h.subset, ?_⟩
    intro x y z hx hy hz hseg
    obtain ⟨hxB, hyB⟩ := h.mem_endpoints_of_mem_openSegment hx hy hz hseg
    exact hB.segment_subset hxB hyB
  · rintro ⟨hBA, h⟩
    exact ⟨hBA, fun x hx y hy z hz hseg ↦ h hx hy hz hseg (left_mem_segment 𝕜 x y)⟩

section AffineMap

variable {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddRightMono 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The preimage of an extreme subset under an affine map is extreme in the preimage
of the ambient set. -/
theorem IsExtreme.preimage_affineMap {A B : Set F} (h : IsExtreme 𝕜 A B) (f : E →ᵃ[𝕜] F) :
    IsExtreme 𝕜 (f ⁻¹' A) (f ⁻¹' B) := by
  refine ⟨fun _ hx ↦ h.subset hx, ?_⟩
  intro x hx y hy z hz hseg
  change f x ∈ B
  have hfseg : f z ∈ openSegment 𝕜 (f x) (f y) :=
    image_openSegment 𝕜 f x y ▸ Set.mem_image_of_mem f hseg
  exact h.left_mem_of_mem_openSegment hx hy hz hfseg

/-- An injective affine map sends an extreme subset to an extreme subset of the image
of the ambient set. -/
theorem IsExtreme.image_affineMap {A B : Set E} (h : IsExtreme 𝕜 A B) (f : E →ᵃ[𝕜] F)
    (hf : Function.Injective f) : IsExtreme 𝕜 (f '' A) (f '' B) := by
  refine ⟨Set.image_mono h.subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
  rw [← image_openSegment 𝕜 f x y] at hseg
  obtain ⟨w, hw, hwz⟩ := hseg
  exact ⟨x, h.left_mem_of_mem_openSegment hx hy hz (hf hwz ▸ hw), rfl⟩

end AffineMap

section

variable {m : ℕ}

/-- A finite family `points` represents the extreme points of `P` when each listed point is an
extreme point of `P`, different indices represent different points, and every extreme point of
`P` appears in the family. -/
@[expose] def IsExtremePointRepresentativeFamily
    (P : Set (Fin m → ℝ))
    {q : ℕ}
    (points : Fin q → Fin m → ℝ) : Prop :=
  (∀ k : Fin q, points k ∈ P.extremePoints ℝ) ∧
    Pairwise (fun k l ↦ points k ≠ points l) ∧
      ∀ x : Fin m → ℝ, x ∈ P.extremePoints ℝ → ∃ k : Fin q, x = points k

/-- Unfolding `IsExtremePointRepresentativeFamily P points` gives membership, pairwise distinctness, and exhaustiveness. -/
theorem isExtremePointRepresentativeFamily_iff
    (P : Set (Fin m → ℝ))
    {q : ℕ}
    (points : Fin q → Fin m → ℝ) :
    IsExtremePointRepresentativeFamily P points ↔
      (∀ k : Fin q, points k ∈ P.extremePoints ℝ) ∧
        Pairwise (fun k l ↦ points k ≠ points l) ∧
          ∀ x : Fin m → ℝ, x ∈ P.extremePoints ℝ → ∃ k : Fin q, x = points k :=
  Iff.rfl

/-- Every member of an extreme-point representative family is an extreme point. -/
theorem IsExtremePointRepresentativeFamily.isExtremePoint
    {P : Set (Fin m → ℝ)}
    {q : ℕ}
    {points : Fin q → Fin m → ℝ}
    (hpoints : IsExtremePointRepresentativeFamily P points)
    (k : Fin q) :
    points k ∈ P.extremePoints ℝ :=
  hpoints.1 k

/-- Distinct indices in an extreme-point representative family denote distinct points. -/
theorem IsExtremePointRepresentativeFamily.ne
    {P : Set (Fin m → ℝ)}
    {q : ℕ}
    {points : Fin q → Fin m → ℝ}
    (hpoints : IsExtremePointRepresentativeFamily P points)
    {k l : Fin q}
    (hkl : k ≠ l) :
    points k ≠ points l :=
  hpoints.2.1 hkl

/-- Every extreme point of the set is listed by an extreme-point representative family. -/
theorem IsExtremePointRepresentativeFamily.exists_eq
    {P : Set (Fin m → ℝ)}
    {q : ℕ}
    {points : Fin q → Fin m → ℝ}
    (hpoints : IsExtremePointRepresentativeFamily P points)
    {x : Fin m → ℝ}
    (hx : x ∈ P.extremePoints ℝ) :
    ∃ k : Fin q, x = points k :=
  hpoints.2.2 x hx

end

@[expose] public section

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]

/-- A point `x ∈ C` is extreme if any open segment with endpoints in `C` containing `x`
has both endpoints equal to `x`. Equivalently, any representation of `x` as a convex
combination of two points of `C` with positive coefficients is trivial. -/
def IsExtremePoint (C : Set E) (x : E) : Prop :=
  x ∈ C ∧ ∀ ⦃y z : E⦄, y ∈ C → z ∈ C → x ∈ openSegment 𝕜 y z → y = x ∧ z = x

/-- The two-endpoint criterion for extreme points agrees with membership in `C.extremePoints 𝕜`. -/
theorem isExtremePoint_iff_mem_extremePoints (C : Set E) (x : E) :
    IsExtremePoint (𝕜 := 𝕜) C x ↔ x ∈ C.extremePoints 𝕜 := by
  constructor
  · rintro ⟨hx, hseg⟩
    exact mem_extremePoints.mpr ⟨hx, fun _ hy _ hz hxyz => hseg hy hz hxyz⟩
  · intro hx
    obtain ⟨hxC, hseg⟩ := mem_extremePoints.mp hx
    exact ⟨hxC, fun y z hy hz hxyz => hseg y hy z hz hxyz⟩

end

/-- The endpoint of a real affine ray with nonzero direction is an extreme point of the ray. -/
lemma mem_extremePoints_endpoint_of_eq_image_add_smul_Ici {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {x0 d : E} (hd : d ≠ 0)
    (hC : C = (fun t : ℝ => x0 + t • d) '' Set.Ici (0 : ℝ)) :
    x0 ∈ C.extremePoints ℝ := by
  classical
  have hx0C : x0 ∈ C := by
    have hx0' : x0 + (0 : ℝ) • d ∈ (fun t : ℝ => x0 + t • d) '' Set.Ici (0 : ℝ) := by
      refine ⟨0, by simp, by simp⟩
    simpa [hC] using hx0'
  refine (isExtremePoint_iff_mem_extremePoints (𝕜 := ℝ) (C := C) (x := x0)).1 ?_
  refine ⟨hx0C, ?_⟩
  intro y z hy hz hxseg
  have hy' : y ∈ (fun t : ℝ => x0 + t • d) '' Set.Ici (0 : ℝ) := by
    simpa [hC] using hy
  have hz' : z ∈ (fun t : ℝ => x0 + t • d) '' Set.Ici (0 : ℝ) := by
    simpa [hC] using hz
  rcases hy' with ⟨ty, hty, rfl⟩
  rcases hz' with ⟨tz, htz, rfl⟩
  rcases hxseg with ⟨a, b, ha, hb, hab, hx⟩
  have hx' :
      (a + b) • x0 + (a * ty + b * tz) • d = x0 := by
    -- Expand the convex combination along the ray.
    simpa [smul_add, add_smul, smul_smul, mul_add, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_left_comm, mul_assoc] using hx
  have hx'' : x0 + (a * ty + b * tz) • d = x0 := by
    simpa [hab, one_smul] using hx'
  have hx''' : (a * ty + b * tz) • d = 0 := by
    have : x0 + (a * ty + b * tz) • d = x0 + 0 := by simpa using hx''
    exact add_left_cancel this
  have hcoeff : a * ty + b * tz = 0 := by
    rcases (smul_eq_zero.mp hx''') with hcoeff | hzero
    · exact hcoeff
    · exact (hd hzero).elim
  have hty0 : ty = 0 := by
    have hty0' : 0 ≤ ty := hty
    have htz0' : 0 ≤ tz := htz
    have hmul_le : a * ty ≤ 0 := by
      have hcoeff' : a * ty = -(b * tz) := by linarith [hcoeff]
      have hnonpos : -(b * tz) ≤ 0 := by
        exact neg_nonpos.mpr (mul_nonneg (le_of_lt hb) htz0')
      simpa [hcoeff'] using hnonpos
    have hmul_ge : 0 ≤ a * ty := mul_nonneg (le_of_lt ha) hty0'
    have hmul_eq : a * ty = 0 := le_antisymm hmul_le hmul_ge
    have ha0 : a ≠ 0 := ne_of_gt ha
    exact (mul_eq_zero.mp hmul_eq).resolve_left ha0
  have htz0 : tz = 0 := by
    have hty0' : 0 ≤ ty := hty
    have htz0' : 0 ≤ tz := htz
    have hmul_le : b * tz ≤ 0 := by
      have hcoeff' : b * tz = -(a * ty) := by linarith [hcoeff]
      have hnonpos : -(a * ty) ≤ 0 := by
        exact neg_nonpos.mpr (mul_nonneg (le_of_lt ha) hty0')
      simpa [hcoeff'] using hnonpos
    have hmul_ge : 0 ≤ b * tz := mul_nonneg (le_of_lt hb) htz0'
    have hmul_eq : b * tz = 0 := le_antisymm hmul_le hmul_ge
    have hb0 : b ≠ 0 := ne_of_gt hb
    exact (mul_eq_zero.mp hmul_eq).resolve_left hb0
  subst ty
  subst tz
  simp
