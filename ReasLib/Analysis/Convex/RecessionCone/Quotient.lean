/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Quotient.Coordinates
public import ReasLib.Analysis.Convex.RecessionCone.Set
public import ReasLib.Analysis.Convex.FinitelyGeneratedCone
public import Mathlib.Tactic.Abel

/-!
# Quotient coordinates modulo lineality

The quotient-coordinate map has the lineality submodule as its kernel and
sends the recession cone to a pointed cone. If the recession cone is
finitely generated, the images of its generators generate the image cone.
Convex and conic combinations in quotient coordinates lift to the
corresponding combinations in the original space up to a lineality vector.
-/

@[expose] public section

open scoped Pointwise BigOperators Matrix

section

variable {n : ℕ}

/-- the quotient-coordinate map modulo the lineality submodule of `P`. -/
noncomputable abbrev linealityQuotientCoordinateMap (P : Set (Fin n → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ]
      (Fin (Module.finrank ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)) → ℝ) :=
  ((Module.finBasis ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)).equivFun.toLinearMap).comp
    (linealitySubmodule ℝ P).mkQ

/-- the quotient-coordinate map kills exactly the lineality submodule. -/
lemma linealityQuotientCoordinateMap_ker (P : Set (Fin n → ℝ)) :
    LinearMap.ker (linealityQuotientCoordinateMap P) = linealitySubmodule ℝ P := by
  -- The canonical quotient coordinates are injective on the quotient, so composing them with the
  -- quotient map does not enlarge the kernel.
  simpa [linealityQuotientCoordinateMap] using
    quotient_coordinate_map_ker_eq_submodule (U := linealitySubmodule ℝ P)

/-- mapping a finitely generated recession cone through the quotient
coordinates maps the seed generators pointwise. -/
lemma linealityQuotientCoordinateImage_eq_cone_image_generators
    (P : Set (Fin n → ℝ))
    {q : ℕ}
    (rays : Fin q → Fin n → ℝ)
    (hrec : recessionCone ℝ P = Conic.cone ℝ (Set.range rays)) :
    linealityQuotientCoordinateMap P '' recessionCone ℝ P =
      Conic.cone ℝ (Set.range fun i : Fin q ↦ linealityQuotientCoordinateMap P (rays i)) := by
  classical
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hrec] at hz
    rcases Conic.mem_cone_iff.mp hz with ⟨m, gens, hgens, hcomb⟩
    refine Conic.mem_cone_iff.mpr ⟨m, fun i ↦ linealityQuotientCoordinateMap P (gens i), ?_, ?_⟩
    · intro i
      rcases hgens i with ⟨j, hj⟩
      exact ⟨j, by simp [hj]⟩
    · rcases hcomb with ⟨coeff, hcoeff_nonneg, hsum⟩
      refine ⟨coeff, hcoeff_nonneg, ?_⟩
      calc
        linealityQuotientCoordinateMap P z
            = linealityQuotientCoordinateMap P (∑ i, coeff i • gens i) := by rw [hsum]
        _ = ∑ i, coeff i • linealityQuotientCoordinateMap P (gens i) := by
              simp [map_sum]
  · intro hx
    rcases Conic.mem_cone_iff.mp hx with ⟨m, gens, hgens, hcomb⟩
    let src : Fin m → Fin n → ℝ := fun i ↦ rays (Classical.choose (hgens i))
    have hsrc_mem :
        ∀ i : Fin m, src i ∈ Set.range rays := by
      intro i
      exact Set.mem_range_self (Classical.choose (hgens i))
    have hsrc_map :
        ∀ i : Fin m, linealityQuotientCoordinateMap P (src i) = gens i := by
      intro i
      exact Classical.choose_spec (hgens i)
    rcases hcomb with ⟨coeff, hcoeff_nonneg, hsum⟩
    let z : Fin n → ℝ := ∑ i, coeff i • src i
    refine ⟨z, ?_, ?_⟩
    · rw [hrec]
      refine Conic.mem_cone_iff.mpr ⟨m, src, ?_, ⟨coeff, hcoeff_nonneg, rfl⟩⟩
      intro i
      exact hsrc_mem i
    · calc
        linealityQuotientCoordinateMap P z
            = ∑ i, coeff i • linealityQuotientCoordinateMap P (src i) := by
                simp [z, map_sum]
        _ = ∑ i, coeff i • gens i := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [hsrc_map i]
        _ = x := hsum.symm

/-- the quotient-coordinate image of the recession cone is pointed. -/
lemma linealityQuotientCoordinateImage_recessionCone_pointed
    (P : Set (Fin n → ℝ)) :
    is_pointed ℝ (linealityQuotientCoordinateMap P '' recessionCone ℝ P) := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro x hx
  rw [mem_linealitySpace_iff] at hx
  have hzero_mem :
      (0 :
        Fin (Module.finrank ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)) → ℝ) ∈
        linealityQuotientCoordinateMap P '' recessionCone ℝ P := by
    refine ⟨0, zero_mem_recessionCone, ?_⟩
    simp [linealityQuotientCoordinateMap]
  have hx_pos :
      x ∈ linealityQuotientCoordinateMap P '' recessionCone ℝ P := by
    simpa using hx hzero_mem 1
  have hx_neg :
      -x ∈ linealityQuotientCoordinateMap P '' recessionCone ℝ P := by
    simpa using hx hzero_mem (-1)
  rcases hx_pos with ⟨u, hu, hu_map⟩
  rcases hx_neg with ⟨v, hv, hv_map⟩
  have huv_submodule : u + v ∈ linealitySubmodule ℝ P := by
    have huv_zero : linealityQuotientCoordinateMap P (u + v) = 0 := by
      rw [LinearMap.map_add, hu_map, hv_map]
      simp
    rw [← linealityQuotientCoordinateMap_ker P, LinearMap.mem_ker]
    exact huv_zero
  have huv_lineality : u + v ∈ linealitySpace ℝ P := by
    rw [mem_linealitySubmodule_iff] at huv_submodule
    exact huv_submodule
  have hu_lineality : u ∈ linealitySpace ℝ P :=
    mem_linealitySpace_of_mem_recessionCone_add hu hv huv_lineality
  have hu_submodule : u ∈ linealitySubmodule ℝ P := by
    rw [mem_linealitySubmodule_iff]
    exact hu_lineality
  have hu_ker : u ∈ LinearMap.ker (linealityQuotientCoordinateMap P) := by
    rw [linealityQuotientCoordinateMap_ker P]
    exact hu_submodule
  have hu_zero : linealityQuotientCoordinateMap P u = 0 := by
    simpa [LinearMap.mem_ker] using hu_ker
  simpa [hu_map] using hu_zero

/-- if the quotient-coordinate image of `z` lies in the convex hull of
the quotient images of `X`, then `z` differs from a point of `convexHull ℝ X` by a lineality
vector. -/
lemma mem_convexHull_add_lineality_of_quotient_mem
    (P X : Set (Fin n → ℝ))
    {z : Fin n → ℝ}
    (hz_map :
      linealityQuotientCoordinateMap P z ∈
        convexHull ℝ (linealityQuotientCoordinateMap P '' X)) :
    z ∈ convexHull ℝ X + linealitySpace ℝ P := by
  let π := linealityQuotientCoordinateMap P
  have himage_subset : π '' X ⊆ π '' convexHull ℝ X := by
    intro w hw
    rcases hw with ⟨x, hxX, rfl⟩
    exact ⟨x, subset_convexHull ℝ X hxX, rfl⟩
  have himage_convex : Convex ℝ (π '' convexHull ℝ X) := by
    intro a ha b hb α β hα hβ hαβ
    rcases ha with ⟨a₀, ha₀, rfl⟩
    rcases hb with ⟨b₀, hb₀, rfl⟩
    refine ⟨α • a₀ + β • b₀, ?_, ?_⟩
    · exact (convex_convexHull ℝ X) ha₀ hb₀ hα hβ hαβ
    · simp [LinearMap.map_add, LinearMap.map_smul]
  have hz_image : π z ∈ π '' convexHull ℝ X := by
    exact (convexHull_min himage_subset himage_convex) hz_map
  rcases hz_image with ⟨c, hc_hull, hc_map⟩
  have hdiff_submodule : z - c ∈ linealitySubmodule ℝ P := by
    have hdiff_zero : π (z - c) = 0 := by
      rw [LinearMap.map_sub, hc_map]
      simp
    rw [← linealityQuotientCoordinateMap_ker P, LinearMap.mem_ker]
    exact hdiff_zero
  have hdiff_lineality : z - c ∈ linealitySpace ℝ P := by
    rw [mem_linealitySubmodule_iff] at hdiff_submodule
    exact hdiff_submodule
  refine Set.mem_add.mpr ⟨c, hc_hull, z - c, hdiff_lineality, ?_⟩
  abel

/-- any conic combination of quotient images of recession generators is
itself the quotient image of a recession direction. -/
lemma mem_linealityQuotientCoordinateImage_recessionCone_of_mem_coneImage
    (P Y : Set (Fin n → ℝ))
    (hY_subset : Y ⊆ recessionCone ℝ P)
    {zq :
      Fin (Module.finrank ℝ ((Fin n → ℝ) ⧸ linealitySubmodule ℝ P)) → ℝ}
    (hzq :
      zq ∈ Conic.cone ℝ (linealityQuotientCoordinateMap P '' Y)) :
    zq ∈ linealityQuotientCoordinateMap P '' recessionCone ℝ P := by
  classical
  rcases Conic.mem_cone_iff.mp hzq with ⟨m, gens, hgens, hcomb⟩
  let ys : Fin m → Fin n → ℝ := fun i ↦ Classical.choose (hgens i)
  have hys_mem : ∀ i : Fin m, ys i ∈ Y := by
    intro i
    exact (Classical.choose_spec (hgens i)).1
  have hys_map :
      ∀ i : Fin m, linealityQuotientCoordinateMap P (ys i) = gens i := by
    intro i
    exact (Classical.choose_spec (hgens i)).2
  rcases hcomb with ⟨coeff, hcoeff_nonneg, hsum⟩
  let z : Fin n → ℝ := ∑ i, coeff i • ys i
  refine ⟨z, ?_, ?_⟩
  · change z ∈ (recessionPointedCone ℝ P : Set (Fin n → ℝ))
    exact
      Conic.PointedCone.conicCombination_mem
        (fun i ↦ hY_subset (hys_mem i))
        ⟨coeff, hcoeff_nonneg, rfl⟩
  · calc
      linealityQuotientCoordinateMap P z
          = ∑ i, coeff i • linealityQuotientCoordinateMap P (ys i) := by
              simp [z, map_sum]
      _ = ∑ i, coeff i • gens i := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hys_map i]
      _ = zq := hsum.symm

/-- if the quotient-coordinate image of a recession direction lies in the
cone generated by the quotient images of `Y`, then the original direction differs from a conic
combination of `Y` by a lineality vector. -/
lemma mem_cone_add_lineality_of_quotient_mem
    (P Y : Set (Fin n → ℝ))
    {z : Fin n → ℝ}
    (_hz : z ∈ recessionCone ℝ P)
    (hz_map :
      linealityQuotientCoordinateMap P z ∈
        Conic.cone ℝ (linealityQuotientCoordinateMap P '' Y)) :
    z ∈ Conic.cone ℝ Y + linealitySpace ℝ P := by
  classical
  rcases Conic.mem_cone_iff.mp hz_map with ⟨m, gens, hgens, hcomb⟩
  let ys : Fin m → Fin n → ℝ := fun i ↦ Classical.choose (hgens i)
  have hys_mem : ∀ i : Fin m, ys i ∈ Y := by
    intro i
    exact (Classical.choose_spec (hgens i)).1
  have hys_map : ∀ i : Fin m, linealityQuotientCoordinateMap P (ys i) = gens i := by
    intro i
    exact (Classical.choose_spec (hgens i)).2
  rcases hcomb with ⟨coeff, hcoeff_nonneg, hsum⟩
  let c : Fin n → ℝ := ∑ i, coeff i • ys i
  have hc_cone : c ∈ Conic.cone ℝ Y := by
    refine Conic.mem_cone_iff.mpr ⟨m, ys, hys_mem, ⟨coeff, hcoeff_nonneg, rfl⟩⟩
  have hmap_eq : linealityQuotientCoordinateMap P z = linealityQuotientCoordinateMap P c := by
    calc
      linealityQuotientCoordinateMap P z = ∑ i, coeff i • gens i := hsum
      _ = ∑ i, coeff i • linealityQuotientCoordinateMap P (ys i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hys_map i]
      _ = linealityQuotientCoordinateMap P c := by
            simp [c, map_sum]
  have hdiff_submodule : z - c ∈ linealitySubmodule ℝ P := by
    have hdiff_zero : linealityQuotientCoordinateMap P (z - c) = 0 := by
      rw [LinearMap.map_sub, hmap_eq]
      simp
    rw [← linealityQuotientCoordinateMap_ker P, LinearMap.mem_ker]
    exact hdiff_zero
  have hdiff_lineality : z - c ∈ linealitySpace ℝ P := by
    rw [mem_linealitySubmodule_iff] at hdiff_submodule
    exact hdiff_submodule
  refine Set.mem_add.mpr ⟨c, hc_cone, z - c, hdiff_lineality, ?_⟩
  abel

end
