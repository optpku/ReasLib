/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.LinearPrecomp
public import ReasLib.Analysis.Convex.Legendre.Subdifferential
import ReasLib.Analysis.Convex.ProperFunctionOn.LinearPrecomp

/-!
# Essential strict convexity under pullback by an adjoint

The Fenchel conjugate of a lower semicontinuous proper essentially smooth convex
function is strictly convex on convex sets where its subdifferential is nonempty.
Pulling this conjugate back by the coordinate adjoint of a surjective linear map
preserves essential strict convexity when the adjoint range meets the relative
interior of the conjugate's effective domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 26.
-/

public section

namespace ReasLib

/-- The conjugate of a lower semicontinuous, proper, essentially smooth convex function
is strictly convex on every convex set of points admitting supporting slopes. -/
private theorem strictConvexOn_conjugate_of_essentiallySmooth {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    (hclosed : LowerSemicontinuous f) (hsmooth : IsEssentiallySmooth f)
    {C : Set (Fin n → ℝ)}
    (hC : ∀ x ∈ C, (subgradientInequalitySet (ERealConvex.fenchelConjugate f) x).Nonempty)
    (hconv : Convex ℝ C) :
    StrictConvexOn ℝ C (fun x => (ERealConvex.fenchelConjugate f x).toReal) := by
  let g := ERealConvex.fenchelConjugate f
  have hp := properConvexFunctionOn_univ_of_jensen f hf
  have hpStar : ProperConvexFunctionOn Set.univ g := proper_fenchelConjugate_of_proper n hp
  have hu := (subgradient_rightUnique_iff_essentiallySmooth f hf hclosed).mpr hsmooth
  have hclosed' : ERealFunction.ClosedConvexFunction f := ⟨hp.1, hclosed⟩
  have hdomStar : (effective_domain g).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty hpStar
  have hdom (x) (hx : x ∈ C) : x ∈ effective_domain g := by
    obtain ⟨s, hs⟩ := hC x hx
    change s ∈ subgradientInequalitySet g x at hs
    rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hdomStar] at hs
    exact (mem_subdifferential_iff_mem_inequalitySet.mp hs).1
  have hcoe (x) (hx : x ∈ C) : ((g x).toReal : EReal) = g x :=
    EReal.coe_toReal (mem_effective_domain.mp (hdom x hx)).ne (hpStar.2.2 x (Set.mem_univ x))
  have hCdom : C ⊆ effectiveDomain Set.univ g := by
    rw [effectiveDomain_univ_eq_effective_domain]
    exact hdom
  have hconvReal := (convexOn_toReal_effectiveDomain hpStar).subset hCdom hconv
  refine ⟨hconv, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ C := hconv hx hy ha.le hb.le hab
  have hj : (g z).toReal ≤ a * (g x).toReal + b * (g y).toReal :=
    hconvReal.2 hx hy ha.le hb.le hab
  apply lt_of_le_of_ne hj
  intro heq
  change (g z).toReal = a * (g x).toReal + b * (g y).toReal at heq
  obtain ⟨s, hs⟩ := hC z hz
  change s ∈ subgradientInequalitySet g z at hs
  have hsupport (w) (hw : w ∈ C) : (g z).toReal + s (w - z) ≤ (g w).toReal := by
    have h := (mem_subgradientInequalitySet.mp hs) w
    rw [← hcoe z hz, ← hcoe w hw, ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  have hbalance : a * s (x - z) + b * s (y - z) = 0 := by
    have hsZ : s z = a * s x + b * s y := by simp [z, smul_eq_mul]
    rw [map_sub, map_sub]
    calc
      a * (s x - s z) + b * (s y - s z) =
          (a * s x + b * s y) - (a + b) * s z := by ring
      _ = 0 := by rw [← hsZ, hab, one_mul, sub_self]
  have hxEq : (g z).toReal + s (x - z) = (g x).toReal := by
    have hxle := hsupport x hx
    have hyle := hsupport y hy
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hxle hne) ha
    have hle := mul_le_mul_of_nonneg_left hyle hb.le
    nlinarith [show (a + b) * (g z).toReal = (g z).toReal by rw [hab, one_mul]]
  have hyEq : (g z).toReal + s (y - z) = (g y).toReal := by
    have hyle := hsupport y hy
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hyle hne) hb
    have hxWeighted := congrArg (fun r : ℝ => a * r) hxEq
    nlinarith [show (a + b) * (g z).toReal = (g z).toReal by rw [hab, one_mul]]
  have hend (w) (hw : w ∈ C) (hew : (g z).toReal + s (w - z) = (g w).toReal) :
      s ∈ subgradientInequalitySet g w := by
    apply mem_subgradientInequalitySet.mpr
    intro t
    have ht := (mem_subgradientInequalitySet.mp hs) t
    have hshift : (g w).toReal + s (t - w) = (g z).toReal + s (t - z) := by
      simp only [map_sub] at hew ⊢
      linarith
    rw [← hcoe w hw, ← EReal.coe_add, hshift, EReal.coe_add, hcoe z hz]
    exact ht
  obtain ⟨p, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective s
  have hrec := ERealConvex.mem_subgradient_iff_mem_conjugate_subgradient f hclosed' hp p
  exact hxy ((dotProductEquiv ℝ (Fin n)).injective
    (hu ((hrec x).mpr (hend x hx hxEq)) ((hrec y).mpr (hend y hy hyEq))))

/-- For a lower semicontinuous, proper, essentially smooth convex function, the pullback
of its conjugate by the coordinate adjoint of a surjective map is essentially strictly
convex when the adjoint range meets the relative interior of the conjugate domain. -/
theorem essentiallyStrictlyConvex_conjugate_comp_coordinateAdjoint {n m : ℕ}
    (f : (Fin n → ℝ) → EReal) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hf : IsJensenProperConvex f) (hclosed : LowerSemicontinuous f)
    (hsmooth : IsEssentiallySmooth f) (hA : Function.Surjective A)
    (hri : ∃ y, A.coordinateAdjoint y ∈ euclideanRelativeInterior_fin n
      (effectiveDomain Set.univ (ERealConvex.fenchelConjugate f))) :
    IsEssentiallyStrictlyConvex (fun y => ERealConvex.fenchelConjugate f (A.coordinateAdjoint y)) := by
  let g := ERealConvex.fenchelConjugate f
  let B := A.coordinateAdjoint
  have hg : ProperConvexFunctionOn Set.univ g :=
    proper_fenchelConjugate_of_proper n (properConvexFunctionOn_univ_of_jensen f hf)
  have hpull : ProperConvexFunctionOn Set.univ (fun y => g (B y)) := by
    obtain ⟨y, hy⟩ := hri
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hy
    exact properConvexFunctionOn_precomp_linearMap_of_mem_effectiveDomain B hg
      (intrinsicInterior_subset hy)
  refine ⟨hpull, ?_⟩
  intro C hC hc
  have himage (x) (hx : x ∈ B '' C) : (subgradientInequalitySet g x).Nonempty := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ERealConvex.subgradientInequalitySet_nonempty_of_precomp g B hg hri
      (Set.nonempty_iff_ne_empty.mpr (hC hy))
  have hstrict := strictConvexOn_conjugate_of_essentiallySmooth f hf hclosed hsmooth
    himage (hc.linear_image B)
  refine ⟨hc, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := hstrict.2 (Set.mem_image_of_mem B hx) (Set.mem_image_of_mem B hy)
    ((A.coordinateAdjoint_injective_of_surjective hA).ne hxy) ha hb hab
  simpa only [map_add, map_smul] using h

end ReasLib
