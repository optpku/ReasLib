/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MixedHull.Extreme
public import ReasLib.Analysis.Convex.MixedHull.FiniteGeneration
import ReasLib.Analysis.Convex.MixedHull.Directions
import ReasLib.Analysis.Convex.Face.Direction.Representatives
import ReasLib.Analysis.Convex.RecessionCone.LinealityProjection
import ReasLib.Geometry.Convex.Cone.FiniteSubmodule
import Mathlib.Tactic.Abel

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
-/

/-!
# Finite generation of closed convex sets with finitely many faces

A nonempty convex set in real coordinate space is finitely generated if its
projection along the lineality space is finitely generated and the kernel is
finitely generated as a cone. This reduction is used to show that a closed
convex set with finitely many faces is a mixed convex hull of finitely many
points and directions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

public section

open scoped Pointwise

/-- A nonempty convex coordinate set is finitely generated if its image under a
projection along its lineality space is finitely generated and the kernel is
generated as a cone by finitely many of its elements. -/
lemma isFinitelyGenerated_of_linealityProjection
    {n : ℕ} {C : Set (Fin n → ℝ)} (hc : Convex ℝ C) (hCne : C.Nonempty)
    {L W : Submodule ℝ (Fin n → ℝ)} (hWL : IsCompl W L)
    {π : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (hker : LinearMap.ker π = L)
    (hrange : LinearMap.range π = W) (hprojW : ∀ w ∈ W, π w = w)
    (hL : (L : Set _) = ((-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C)) :
    let K := π '' C;
      IsFinitelyGeneratedConvexSet n K →
      (∃ SL, Set.Finite SL ∧ SL ⊆ (L : Set _) ∧ (L : Set _) ⊆ cone n SL) →
      IsFinitelyGeneratedConvexSet n C := by
  classical
  intro K hKgen hSL
  rcases hKgen with ⟨S₀K, S₁K, hS₀Kfinite, hS₁Kfinite, hKeq⟩
  rcases hSL with ⟨SL, hSLfinite, hSLsubset, hLsubset⟩
  have hpre :
      (C = π ⁻¹' K) ∧ (K ⊆ (W : Set _)) ∧ K.Nonempty := by
    simpa [K] using
      (preimage_image_eq_of_ker_eq_coordinateLineality
        (n := n) (C := C) hc hCne (L := L) (W := W) hWL (π := π) hker hrange hL)
  have hCpre : C = π ⁻¹' K := hpre.1
  have hKsubsetW : K ⊆ (W : Set _) := hpre.2.1
  have hKne : K.Nonempty := hpre.2.2
  let S₁ : Set (Fin n → ℝ) := S₁K ∪ SL
  have hS₁finite : Set.Finite S₁ := hS₁Kfinite.union hSLfinite
  refine ⟨S₀K, S₁, hS₀Kfinite, hS₁finite, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hxK : π x ∈ K := by
      have hx' : x ∈ π ⁻¹' K := by
        simpa [hCpre] using hx
      simpa using hx'
    have hxK' : π x ∈ mixedConvexHull (n := n) S₀K S₁K := by
      simpa [hKeq] using hxK
    have hrepr := mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone (n := n) S₀K S₁K
    have hxK'' : π x ∈ convexHull ℝ S₀K + cone n S₁K := by
      have hxK''' : π x ∈ convexHull ℝ (S₀K + ray n S₁K) := by
        simpa [hrepr.1] using hxK'
      simpa [hrepr.2] using hxK'''
    rcases (Set.mem_add).1 hxK'' with ⟨u, huS₀, v, hvS₁, hsum⟩
    have hxL : x - π x ∈ (L : Set _) := by
      have hkerxy : x - π x ∈ LinearMap.ker π := by
        apply (LinearMap.mem_ker).2
        calc
          π (x - π x) = π x - π (π x) := by simp
          _ = 0 := by
            have hpx : π (π x) = π x := by
              have hpx' : π x ∈ W := hKsubsetW hxK
              exact hprojW (π x) hpx'
            simp [hpx]
      simpa [hker] using hkerxy
    have hxLcone : x - π x ∈ cone n SL := hLsubset hxL
    have hvS₁' : v ∈ cone n S₁ := by
      have hsub : S₁K ⊆ S₁ := by
        intro d hd
        exact Or.inl hd
      exact coordinateCone_mono (n := n) (S := S₁K) (T := S₁) hsub hvS₁
    have hxLcone' : x - π x ∈ cone n S₁ := by
      have hsub : SL ⊆ S₁ := by
        intro d hd
        exact Or.inr hd
      exact coordinateCone_mono (n := n) (S := SL) (T := S₁) hsub hxLcone
    have hsum' : v + (x - π x) ∈ cone n S₁ := by
      rw [cone_eq_pointedConeHull] at hvS₁' hxLcone' ⊢
      exact (PointedCone.hull ℝ S₁).add_mem hvS₁' hxLcone'
    have hxmem : x ∈ convexHull ℝ S₀K + cone n S₁ := by
      refine Set.mem_add.2 ?_
      refine ⟨u, huS₀, v + (x - π x), hsum', ?_⟩
      have hsum'' : u + (v + (x - π x)) = x := by
        calc
          u + (v + (x - π x)) = (u + v) + (x - π x) := by
            simp [add_assoc]
          _ = π x + (x - π x) := by
            simp [hsum]
          _ = x := by abel
      exact hsum''
    have hreprS₁ := mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone (n := n) S₀K S₁
    have hxmem' : x ∈ mixedConvexHull (n := n) S₀K S₁ := by
      have hxmem'' : x ∈ convexHull ℝ (S₀K + ray n S₁) := by
        simpa [hreprS₁.2] using hxmem
      simpa [hreprS₁.1] using hxmem''
    simpa using hxmem'
  · have hconv : Convex ℝ C := hc
    have hS₀subsetC : S₀K ⊆ C := by
      intro x hx
      have hx' : x ∈ mixedConvexHull (n := n) S₀K S₁K := by
        have hxray : x ∈ S₀K + ray n S₁K := by
          have h0ray : (0 : Fin n → ℝ) ∈ ray n S₁K := by
            change (0 : Fin n → ℝ) ∈ Set.insert 0 (rayNonneg n S₁K)
            exact (Set.mem_insert_iff).2 (Or.inl rfl)
          have hxray' : x + 0 ∈ S₀K + ray n S₁K := Set.add_mem_add hx h0ray
          simpa using hxray'
        exact (add_ray_subset_mixedConvexHull (n := n) S₀K S₁K) hxray
      have hxK : x ∈ K := by
        simpa [hKeq] using hx'
      have hxW : x ∈ W := hKsubsetW hxK
      have hpx : π x = x := hprojW x hxW
      have hxpre : x ∈ π ⁻¹' K := by
        have : π x ∈ K := by simpa [hpx] using hxK
        simpa using this
      simpa [hCpre] using hxpre
    have hrecC :
        ∀ d ∈ S₁, ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C := by
      intro d hd x hx t ht
      rcases hd with hd | hd
      · have hdrecK : d ∈ Set.rayRecessionCone ℝ K := by
          intro z hz s hs
          have hz' : z ∈ mixedConvexHull (n := n) S₀K S₁K := by
            simpa [hKeq] using hz
          have hrec := rayRecessionCone_mixedConvexHull_contains hd hz' s hs
          simpa [hKeq] using hrec
        have hdW : d ∈ W := rayRecessionCone_subset_submodule hKsubsetW hKne hdrecK
        have hpd : π d = d := hprojW d hdW
        have hxK : π x ∈ K := by
          have hx' : x ∈ π ⁻¹' K := by
            simpa [hCpre] using hx
          simpa using hx'
        have hxK' : π x + t • d ∈ K := by
          have hxK'' : π x ∈ mixedConvexHull (n := n) S₀K S₁K := by
            simpa [hKeq] using hxK
          have hrec := rayRecessionCone_mixedConvexHull_contains hd hxK'' t ht
          simpa [hKeq] using hrec
        have hpi : π (x + t • d) = π x + t • d := by
          calc
            π (x + t • d) = π x + π (t • d) := by simp
            _ = π x + t • π d := by simp
            _ = π x + t • d := by simp [hpd]
        have hxpre : x + t • d ∈ π ⁻¹' K := by
          have : π (x + t • d) ∈ K := by
            simpa [hpi] using hxK'
          simpa using this
        simpa [hCpre] using hxpre
      ·
        have hdL : d ∈ (L : Set _) := hSLsubset hd
        have hdLineal : d ∈ ((-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C) := by
          simpa [hL] using hdL
        have hdrec : d ∈ Set.rayRecessionCone ℝ C := hdLineal.2
        exact Set.mem_rayRecessionCone_iff.mp hdrec hx t ht
    have hmem_family :
        Convex ℝ C ∧ S₀K ⊆ C ∧
          ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C := by
      refine ⟨hconv, hS₀subsetC, ?_⟩
      intro d hd x hx t ht
      exact hrecC d hd x hx t ht
    have hxsub :
        mixedConvexHull (n := n) S₀K S₁ ⊆ C := by
      simpa [mixedConvexHull] using (Set.sInter_subset_of_mem hmem_family)
    exact hxsub

/-- A closed convex set in real coordinate space with finitely many faces is the
mixed convex hull of finitely many points and finitely many directions. -/
lemma isFinitelyGenerated_of_isClosed_of_finite_faces
    {n : ℕ} {C : Set (Fin n → ℝ)} (hc : Convex ℝ C) :
    (IsClosed C ∧ {C' : Set (Fin n → ℝ) | IsFace (𝕜 := ℝ) C C'}.Finite) →
      IsFinitelyGeneratedConvexSet n C := by
  classical
  rintro ⟨hclosed, hfaces⟩
  have generateWithoutLines (K : Set (Fin n → ℝ)) (hKconv : Convex ℝ K)
      (hKclosed : IsClosed K) (hKfaces : {F | IsFace (𝕜 := ℝ) K F}.Finite)
      (hNoLines : ¬ ∃ y : Fin n → ℝ, y ≠ 0 ∧
        y ∈ (-Set.rayRecessionCone ℝ K) ∩ Set.rayRecessionCone ℝ K) :
      IsFinitelyGeneratedConvexSet n K := by
    have hPoints : (K.extremePoints ℝ).Finite := by
      refine Set.Finite.of_injOn (f := singleton) ?_ Set.singleton_injective.injOn hKfaces
      intro x hx
      exact (isFace_singleton_iff_isExtremePoint (𝕜 := ℝ) K x).2
        ⟨hKconv, (isExtremePoint_iff_mem_extremePoints (𝕜 := ℝ) K x).2 hx⟩
    obtain ⟨S₁, hS₁, hcover, hsubset⟩ :=
      exists_finite_extremeDirection_representatives hKfaces
    refine ⟨K.extremePoints ℝ, S₁, hPoints, hS₁, ?_⟩
    refine (closedConvex_eq_mixedConvexHull_extremePoints_extremeDirections
      K hKclosed hKconv hNoLines).trans ?_
    apply mixedConvexHull_eq_of_direction_smul_cover hsubset
    intro d hd
    obtain ⟨d₀, hd₀, t, ht, heq⟩ := hcover d hd
    exact ⟨d₀, hd₀, t, ht.le, heq⟩
  by_cases hNoLines : ¬ ∃ y : Fin n → ℝ, y ≠ 0 ∧
      y ∈ (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C
  · exact generateWithoutLines C hc hclosed hfaces hNoLines
  · by_cases hCne : C.Nonempty
    · obtain ⟨L, hL, W, hWL, π, hker, hrange, hprojW, _⟩ :=
        exists_projection_complement_lineality hc hCne
      obtain ⟨hKclosed, hKfaces, hKNoLines⟩ :=
        projection_closed_finiteFaces_noLines hc hclosed hfaces hCne hWL hker hrange hprojW hL
      exact isFinitelyGenerated_of_linealityProjection hc hCne hWL hker hrange hprojW hL
        (generateWithoutLines (π '' C) (hc.linear_image π) hKclosed hKfaces hKNoLines)
        (exists_finite_submodule_cone_generators L)
    · rw [Set.not_nonempty_iff_eq_empty.mp hCne]
      exact ⟨∅, ∅, Set.finite_empty, Set.finite_empty, (mixedConvexHull_empty_points ∅).symm⟩
