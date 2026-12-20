/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Quotient
public import ReasLib.Analysis.Convex.MatrixPolyhedron.ExtremeRay
public import ReasLib.Analysis.Convex.MinimalFace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel

/-!
# Faces from the quotient by lineality

An extreme point of the image of a set under its lineality quotient map lifts
to a minimal face, namely its fiber in the original set. When the quotient
image of the recession cone is polyhedral and pointed, the preimage of an
extreme ray within the recession cone is an exposed face. Its affine dimension
is one more than the dimension of the lineality submodule.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 3.12.
-/

public section

open scoped Pointwise

variable {n : ℕ}

/-- The fiber in `P` over an extreme point of its image under the lineality quotient
coordinate map is a minimal face of `P`. -/
lemma linealityQuotientExtremePointFiber_isMinimalFace
    (P : Set (Fin n → ℝ))
    {q : Fin (Module.finrank ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)) → ℝ}
    (hq : q ∈ (linealityQuotientCoordinateMap P '' P).extremePoints ℝ) :
    IsMinimalFaceOf ℝ P
      (P ∩ linealityQuotientCoordinateMap P ⁻¹' ({q} : Set _)) := by
  let π := linealityQuotientCoordinateMap P
  have hq_image : q ∈ π '' P := extremePoints_subset hq
  rcases hq_image with ⟨p, hpP, hpq⟩
  rw [isMinimalFaceOf_iff]
  refine ⟨⟨p, hpP, by simpa [π, hpq]⟩, ?_, ?_⟩
  · refine
      { subset := Set.inter_subset_left
        left_mem_of_mem_openSegment := ?_ }
    intro x hxP y hyP z hzF hz_open
    have hzq : π z = q := by simpa [π] using hzF.2
    rcases hz_open with ⟨a, b, ha, hb, hab, hz⟩
    have hq_open : q ∈ openSegment ℝ (π x) (π y) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      calc
        a • π x + b • π y = π (a • x + b • y) := by simp [π]
        _ = π z := by rw [hz]
        _ = q := hzq
    have hπx : π x = q :=
      (mem_extremePoints_iff_left.mp hq).2 (π x) ⟨x, hxP, rfl⟩
        (π y) ⟨y, hyP, rfl⟩ hq_open
    exact ⟨hxP, by simpa [π, hπx]⟩
  · intro G hG_nonempty hG_extreme hGF
    obtain ⟨g, hgG⟩ := hG_nonempty
    have hgF := hGF hgG
    intro r hrF
    have hmaps : π r = π g := by
      have hrq : π r = q := by simpa [π] using hrF.2
      have hgq : π g = q := by simpa [π] using hgF.2
      exact hrq.trans hgq.symm
    have hdiff_ker : r - g ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker]
      rw [LinearMap.map_sub, hmaps, sub_self]
    have hdiff_lineality : r - g ∈ linealitySpace ℝ P := by
      rw [linealityQuotientCoordinateMap_ker P] at hdiff_ker
      exact mem_linealitySubmodule_iff.mp hdiff_ker
    have hmirror : g - (r - g) ∈ P := by
      rw [mem_linealitySpace_iff] at hdiff_lineality
      have hmirror' := hdiff_lineality hgF.1 (-1)
      simpa only [neg_one_smul, sub_eq_add_neg] using hmirror'
    have hrightP : g + (r - g) ∈ P := by
      convert hrF.1 using 1 <;> abel
    have hsegment : g ∈ openSegment ℝ (g - (r - g)) (g + (r - g)) :=
      mem_openSegment_sub_add g (r - g)
    have hright : g + (r - g) ∈ G :=
      hG_extreme.right_mem_of_mem_openSegment hmirror hrightP hgG hsegment
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hright

/-- If the image of the recession cone of `P` under the lineality quotient coordinate map
is polyhedral and pointed, the fiber in the recession cone over an extreme ray of that
image is exposed. Its affine direction has dimension one more than the lineality submodule. -/
lemma linealityQuotientExtremeRayFiber_isExposed_finrank
    (P : Set (Fin n → ℝ))
    (hImage_polyhedral :
      is_polyhedral_cone
        (linealityQuotientCoordinateMap P '' recessionCone ℝ P))
    (hImage_pointed :
      is_pointed ℝ (linealityQuotientCoordinateMap P '' recessionCone ℝ P))
    {d : Fin (Module.finrank ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)) → ℝ}
    (hd_extreme :
      IsExtremeRayOfCone
        (linealityQuotientCoordinateMap P '' recessionCone ℝ P) d) :
    IsExposed ℝ (recessionCone ℝ P)
        (recessionCone ℝ P ∩ linealityQuotientCoordinateMap P ⁻¹' Conic.ray ℝ d) ∧
      Module.finrank ℝ
          (affineSpan ℝ
            (recessionCone ℝ P ∩ linealityQuotientCoordinateMap P ⁻¹' Conic.ray ℝ d)).direction =
        Module.finrank ℝ (linealitySubmodule ℝ P) + 1 := by
  let π := linealityQuotientCoordinateMap P
  let K : Set (Fin n → ℝ) := recessionCone ℝ P
  let C : Set (Fin (Module.finrank ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)) → ℝ) := π '' K
  let R : Set (Fin n → ℝ) := K ∩ π ⁻¹' Conic.ray ℝ d
  have hRay_exposed : IsExposed ℝ C (Conic.ray ℝ d) :=
    IsExtremeRayOfCone.isExposed_of_polyhedral_pointed C hImage_polyhedral hImage_pointed hd_extreme
  have hRay_nonempty : (Conic.ray ℝ d).Nonempty := ⟨0, Conic.ray_zero_mem⟩
  obtain ⟨l, hl⟩ := hRay_exposed hRay_nonempty
  have hR_exposed : IsExposed ℝ K R := by
    intro _
    let pulled : StrongDual ℝ (Fin n → ℝ) :=
      l.comp (LinearMap.toContinuousLinearMap π)
    refine ⟨pulled, ?_⟩
    ext x
    constructor
    · intro hx
      have hxRay : π x ∈ Conic.ray ℝ d := hx.2
      have hxMax : π x ∈ {q ∈ C | ∀ q' ∈ C, l q' ≤ l q} := by
        rw [← hl]
        exact hxRay
      refine ⟨hx.1, ?_⟩
      intro y hyK
      exact hxMax.2 (π y) ⟨y, hyK, rfl⟩
    · intro hx
      refine ⟨hx.1, ?_⟩
      rw [hl]
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      intro q hqC
      rcases hqC with ⟨y, hyK, rfl⟩
      exact hx.2 y hyK
  have hd_mem : d ∈ C := hd_extreme.mem
  rcases hd_mem with ⟨u, huK, hu_map⟩
  have hd_ne : d ≠ 0 := extremeRay_ne_zero hd_extreme
  have hu_not_lineality : u ∉ linealitySubmodule ℝ P := by
    intro huL
    have huKer : u ∈ LinearMap.ker π := by
      rw [linealityQuotientCoordinateMap_ker P]
      exact huL
    have huZero : π u = 0 := by simpa [LinearMap.mem_ker] using huKer
    exact hd_ne (hu_map ▸ huZero)
  have hzeroR : (0 : Fin n → ℝ) ∈ R := by
    refine ⟨zero_mem_recessionCone, ?_⟩
    change π 0 ∈ Conic.ray ℝ d
    simpa using (Conic.ray_zero_mem : (0 : _) ∈ Conic.ray ℝ d)
  have huR : u ∈ R := by
    refine ⟨huK, ?_⟩
    change π u ∈ Conic.ray ℝ d
    rw [hu_map]
    exact Conic.mem_ray_iff.mpr ⟨1, zero_le_one, by simp⟩
  have hlineality_subset_R : (linealitySubmodule ℝ P : Set (Fin n → ℝ)) ⊆ R := by
    intro z hzL
    have hzRec : z ∈ recessionCone ℝ P := by
      have hzLin : z ∈ linealitySpace ℝ P := mem_linealitySubmodule_iff.mp hzL
      rw [linealitySpace_eq_recessionCone_inter_neg] at hzLin
      exact hzLin.1
    have hzKer : z ∈ LinearMap.ker π := by
      rw [linealityQuotientCoordinateMap_ker P]
      exact hzL
    refine ⟨hzRec, ?_⟩
    change π z ∈ Conic.ray ℝ d
    have hzZero : π z = 0 := by simpa [LinearMap.mem_ker] using hzKer
    simpa [hzZero] using (Conic.ray_zero_mem : (0 : _) ∈ Conic.ray ℝ d)
  have hspanR : Submodule.span ℝ R = linealitySubmodule ℝ P ⊔ ℝ ∙ u := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro z hzR
      rcases Conic.mem_ray_iff.mp hzR.2 with ⟨μ, hμ, hmap⟩
      have hdiffKer : z - μ • u ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, LinearMap.map_sub, LinearMap.map_smul, hu_map, hmap]
        simp
      have hdiffL : z - μ • u ∈ linealitySubmodule ℝ P := by
        rwa [linealityQuotientCoordinateMap_ker P] at hdiffKer
      have hdiffSup : z - μ • u ∈ linealitySubmodule ℝ P ⊔ ℝ ∙ u :=
        Submodule.mem_sup_left hdiffL
      have hsmulSup : μ • u ∈ linealitySubmodule ℝ P ⊔ ℝ ∙ u :=
        Submodule.mem_sup_right (Submodule.smul_mem (ℝ ∙ u) μ (Submodule.mem_span_singleton_self u))
      change z ∈ linealitySubmodule ℝ P ⊔ ℝ ∙ u
      simpa only [sub_add_cancel] using
        (linealitySubmodule ℝ P ⊔ ℝ ∙ u).add_mem hdiffSup hsmulSup
    · refine sup_le ?_ ?_
      · intro z hzL
        exact Submodule.subset_span (hlineality_subset_R hzL)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span huR
  have hdirection : (affineSpan ℝ R).direction = Submodule.span ℝ R := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hzeroR]
    congr 1
    ext z
    simp [vsub_eq_sub]
  refine ⟨hR_exposed, ?_⟩
  rw [hdirection, hspanR]
  exact Submodule.finrank_sup_span_singleton hu_not_lineality
