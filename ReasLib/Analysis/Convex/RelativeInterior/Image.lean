/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.QuasiRelativeInterior
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Abel

/-!
# Relative interiors of images and differences

In finite dimensions, taking the relative interior of a nonempty convex
set commutes with linear images and with Minkowski differences of
nonempty convex sets. For strong relative interiors, the origin
condition for `D - L '' C` is equivalent to the product origin condition
for `C ×ˢ D` minus the graph of `L`. A cone condition checked on generating
subsets of `C` and `D` suffices for both origin conditions.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and
  Monotone Operator Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

open Set
open scoped Pointwise

universe u v

section FiniteDimensional

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

/-- For a nonempty convex set `C` in a finite-dimensional real Hilbert space, a continuous
linear map into a finite-dimensional real Hilbert space sends the relative interior of `C`
onto the relative interior of its image. -/
theorem ContinuousLinearMap.relativeInterior_image_of_finiteDimensional
    (L : H →L[ℝ] K) (C : Set H) (hC_nonempty : C.Nonempty) (hC_convex : Convex ℝ C) :
    ri (L '' C) = L '' ri C := by
  have hri_nonempty : (ri C).Nonempty :=
    Convex.relativeInterior_nonempty hC_nonempty hC_convex
  have hqri_nonempty : (qri C).Nonempty := by
    rw [← Convex.relativeInterior_eq_quasiRelativeInterior hC_convex]
    exact hri_nonempty
  calc
    ri (L '' C) = L '' qri C :=
      ContinuousLinearMap.relativeInterior_image L hC_convex hqri_nonempty
    _ = L '' ri C := by
      rw [← Convex.relativeInterior_eq_quasiRelativeInterior hC_convex]

/-- For nonempty convex sets `C` and `D` in a finite-dimensional real Hilbert space, the
relative interior of the Minkowski difference `C - D` equals `ri C - ri D`. -/
theorem Convex.relativeInterior_sub
    (C D : Set H) (hC_nonempty : C.Nonempty) (hD_nonempty : D.Nonempty)
    (hC_convex : Convex ℝ C) (hD_convex : Convex ℝ D) :
    ri (C - D) = ri C - ri D := by
  -- Use the L² norm on the product to obtain an inner product space.
  let e : WithLp 2 (H × H) ≃L[ℝ] H × H := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  let S : Set (WithLp 2 (H × H)) := e.symm '' (C ×ˢ D : Set (H × H))
  let L : WithLp 2 (H × H) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H H - ContinuousLinearMap.snd ℝ H H).comp e.toContinuousLinearMap
  have hS_nonempty : S.Nonempty := by
    -- The transported product set is nonempty because `C ×ˢ D` is.
    simpa [S] using Set.Nonempty.image e.symm (hC_nonempty.prod hD_nonempty)
  have hS_convex : Convex ℝ S := by
    -- Linear equivalences preserve convexity of the product set.
    simpa [S] using Convex.linear_image (hC_convex.prod hD_convex) e.symm.toLinearMap
  have himage_prod_sub (T U : Set H) :
      L '' (e.symm '' (T ×ˢ U : Set (H × H))) = T - U := by
    ext x
    constructor
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      rw [Set.mem_sub]
      refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
      simp [L, e]
    · intro hx
      rw [Set.mem_sub] at hx
      rcases hx with ⟨t, ht, u, hu, rfl⟩
      refine ⟨e.symm (t, u), ?_, ?_⟩
      · exact ⟨(t, u), ⟨ht, hu⟩, rfl⟩
      · simp [L, e]
  have hriS : ri S = e.symm '' (ri C ×ˢ ri D : Set (H × H)) := by
    -- Transport the product intrinsic interior across the `WithLp` affine equivalence and then
    -- rewrite the factors back to relative interiors on `H`.
    let φ := e.symm.toLinearEquiv.toAffineEquiv
    calc
      ri S = _root_.intrinsicInterior ℝ S := by
        rw [Convex.relativeInterior_eq_intrinsicInterior hS_convex]
      _ = φ '' _root_.intrinsicInterior ℝ (C ×ˢ D : Set (H × H)) :=
        φ.intrinsicInterior_image (C ×ˢ D)
      _ = φ '' (_root_.intrinsicInterior ℝ C ×ˢ _root_.intrinsicInterior ℝ D) := by
        rw [intrinsicInterior_prod_eq]
      _ = e.symm '' (ri C ×ˢ ri D : Set (H × H)) := by
        change φ '' (_root_.intrinsicInterior ℝ C ×ˢ _root_.intrinsicInterior ℝ D) =
          φ '' (ri C ×ˢ ri D)
        rw [← Convex.relativeInterior_eq_intrinsicInterior hC_convex,
          ← Convex.relativeInterior_eq_intrinsicInterior hD_convex]
  -- Apply the image formula to the subtraction map, whose image on the product is the
  -- Minkowski difference.
  calc
    ri (C - D) = ri (L '' S) := by
      rw [himage_prod_sub C D]
    _ = L '' ri S :=
      L.relativeInterior_image_of_finiteDimensional S hS_nonempty hS_convex
    _ = L '' (e.symm '' (ri C ×ˢ ri D : Set (H × H))) := by
      rw [hriS]
    _ = ri C - ri D := by
      rw [himage_prod_sub (ri C) (ri D)]

end FiniteDimensional

section StrongRelativeInterior

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- For nonempty convex sets `C` and `D`, the origin belongs to the strong relative interior
of `D - L '' C` exactly when the product origin belongs to the strong relative interior of
the difference of `C ×ˢ D` and the graph of `L`. -/
theorem ContinuousLinearMap.zero_mem_sri_sub_image_iff_prod_sub_graph
    {C : Set H} {D : Set K} (hC_nonempty : C.Nonempty) (hD_nonempty : D.Nonempty)
    (hC_convex : Convex ℝ C) (hD_convex : Convex ℝ D) (L : H →L[ℝ] K) :
    (0 : K) ∈ sri (D - L '' C) ↔
      (0 : H × K) ∈ sri (C ×ˢ D - (L.toLinearMap.graph : Set (H × K))) := by
  let S : Set K := D - L '' C
  let T : Set (H × K) := C ×ˢ D - (L.toLinearMap.graph : Set (H × K))
  let Φ : H × K →L[ℝ] K := ContinuousLinearMap.snd ℝ H K - L.comp (ContinuousLinearMap.fst ℝ H K)
  let ι : K →L[ℝ] H × K := ContinuousLinearMap.inr ℝ H K
  have hΦ (p : H × K) : Φ p = p.2 - L p.1 := rfl
  have hsection (w : K) : Φ (ι w) = w := by simp [hΦ, ι]
  have hS_nonempty : S.Nonempty := hD_nonempty.sub (hC_nonempty.image L)
  have hS_convex : Convex ℝ S := hD_convex.sub (hC_convex.linear_image L.toLinearMap)
  have hT_nonempty : T.Nonempty :=
    (hC_nonempty.prod hD_nonempty).sub ⟨0, L.toLinearMap.graph.zero_mem⟩
  have hT_convex : Convex ℝ T := (hC_convex.prod hD_convex).sub L.toLinearMap.graph.convex
  -- Subtracting the graph makes the product difference a full preimage of the image difference.
  have hfiber (p : H × K) : p ∈ T ↔ Φ p ∈ S := by
    constructor
    · intro hp
      obtain ⟨q, hq, z, hz, rfl⟩ := Set.mem_sub.mp hp
      have hz' : z.2 = L z.1 := (LinearMap.mem_graph_iff L.toLinearMap z).mp hz
      refine Set.mem_sub.mpr ⟨q.2, hq.2, L q.1, ⟨q.1, hq.1, rfl⟩, ?_⟩
      rw [hΦ]
      change q.2 - L q.1 = (q.2 - z.2) - L (q.1 - z.1)
      rw [hz', map_sub]
      abel
    · intro hp
      obtain ⟨y, hy, _, ⟨x, hx, rfl⟩, hxy⟩ := Set.mem_sub.mp hp
      rw [hΦ] at hxy
      let z := x - p.1
      refine Set.mem_sub.mpr ⟨(x, y), ⟨hx, hy⟩, (z, L z), ?_, ?_⟩
      · exact (LinearMap.mem_graph_iff L.toLinearMap (z, L z)).mpr rfl
      · apply Prod.ext
        · change x - (x - p.1) = p.1
          abel
        · change y - L (x - p.1) = p.2
          rw [map_sub]
          calc
            y - (L x - L p.1) = (y - L x) + L p.1 := by abel
            _ = p.2 := by rw [hxy, sub_add_cancel]
  have hcone (p : H × K) : p ∈ cone T ↔ Φ p ∈ cone S := by
    rw [mem_cone_iff_exists_pos_smul_mem hT_convex, mem_cone_iff_exists_pos_smul_mem hS_convex]
    constructor
    · rintro ⟨a, ha, hp⟩
      obtain ⟨q, hq, rfl⟩ := Set.mem_smul_set.mp hp
      exact ⟨a, ha, Set.mem_smul_set.mpr ⟨Φ q, (hfiber q).mp hq, (map_smul Φ a q).symm⟩⟩
    · rintro ⟨a, ha, hp⟩
      obtain ⟨w, hw, hwp⟩ := Set.mem_smul_set.mp hp
      have hq : Φ (a⁻¹ • p) = w := by
        rw [map_smul, ← hwp, inv_smul_smul₀ ha.ne']
      exact ⟨a, ha, Set.mem_smul_set.mpr
        ⟨a⁻¹ • p, (hfiber _).mpr (hq.symm ▸ hw), smul_inv_smul₀ ha.ne' p⟩⟩
  have hΦ_span : Set.MapsTo Φ (Submodule.span ℝ T : Set (H × K)) (Submodule.span ℝ S : Set K) := by
    intro p hp
    exact (Submodule.span_mono (show Φ '' T ⊆ S from
      fun _ ⟨q, hq, heq⟩ ↦ heq ▸ (hfiber q).mp hq))
      (Submodule.image_span_subset_span Φ.toLinearMap T ⟨p, hp, rfl⟩)
  have hι_span : Set.MapsTo ι (Submodule.span ℝ S : Set K) (Submodule.span ℝ T : Set (H × K)) := by
    have hι_image : ι '' S ⊆ T := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hfiber _).mpr (by simpa only [hsection] using hw)
    intro w hw
    exact (Submodule.span_mono hι_image)
      (Submodule.image_span_subset_span ι.toLinearMap S ⟨w, hw, rfl⟩)
  have hΦ_closedSpan := hΦ_span.closure Φ.continuous
  have hι_closedSpan := hι_span.closure ι.continuous
  change (0 : K) ∈ sri S ↔ (0 : H × K) ∈ sri T
  rw [Convex.zero_mem_strongRelativeInterior_iff_cone_eq_closedSpan hS_nonempty hS_convex,
    Convex.zero_mem_strongRelativeInterior_iff_cone_eq_closedSpan hT_nonempty hT_convex]
  constructor
  · intro hS
    refine Subset.antisymm (Set.cone_subset_closedSpan T) fun p hp ↦ (hcone p).mpr ?_
    rw [hS]
    exact hΦ_closedSpan hp
  · intro hT
    refine Subset.antisymm (Set.cone_subset_closedSpan S) fun w hw ↦ ?_
    have hmem : ι w ∈ cone T := by
      rw [hT]
      exact hι_closedSpan hw
    simpa only [hsection] using (hcone (ι w)).mp hmem

variable {A C : Set H} {B D : Set K}

/-- For nonempty convex sets `C` and `D`, if `A ⊆ C ⊆ closure (convexHull ℝ A)` and
`B ⊆ D ⊆ closure (convexHull ℝ B)`, and if `cone (B - L '' A)` equals the closed span of
`B - L '' A`, then the origin belongs to the strong relative interior of `D - L '' C`. -/
theorem ContinuousLinearMap.zero_mem_sri_sub_image_of_subset_closure_convexHull
    (L : H →L[ℝ] K)
    (hC_nonempty : C.Nonempty) (hD_nonempty : D.Nonempty)
    (hC_convex : Convex ℝ C) (hD_convex : Convex ℝ D) (hAC : A ⊆ C)
    (hC_subset : C ⊆ closure (convexHull ℝ A)) (hBD : B ⊆ D)
    (hD_subset : D ⊆ closure (convexHull ℝ B))
    (hcone :
      cone (B - L '' A) =
        ((Submodule.span ℝ (B - L '' A)).topologicalClosure : Set K)) :
    (0 : K) ∈ sri (D - L '' C) := by
  let S : Set K := D - L '' C
  let U : Submodule ℝ K := (Submodule.span ℝ (B - L '' A)).topologicalClosure
  let Ψ : H × K →L[ℝ] K :=
    (ContinuousLinearMap.snd ℝ H K) - L.comp (ContinuousLinearMap.fst ℝ H K)
  have hS_nonempty : S.Nonempty := by
    rcases hC_nonempty with ⟨x, hx⟩
    rcases hD_nonempty with ⟨y, hy⟩
    refine ⟨y - L x, ?_⟩
    exact Set.mem_sub.mpr ⟨y, hy, L x, ⟨x, hx, rfl⟩, rfl⟩
  have hS_convex : Convex ℝ S := by
    dsimp [S]
    exact hD_convex.sub (hC_convex.linear_image L.toLinearMap)
  have hBA_subset_S : B - L '' A ⊆ S := by
    intro w hw
    rcases Set.mem_sub.mp hw with ⟨y, hy, Lx, hx_im, hw_eq⟩
    rcases hx_im with ⟨x, hx, rfl⟩
    exact Set.mem_sub.mpr ⟨y, hBD hy, L x, ⟨x, hAC hx, rfl⟩, hw_eq⟩
  have hPsi_image_prod :
      Ψ '' (A ×ˢ B) = B - L '' A := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hp with ⟨hx, hy⟩
      exact Set.mem_sub.mpr ⟨p.2, hy, L p.1, ⟨p.1, hx, rfl⟩, by simp [Ψ]⟩
    · intro hw
      rcases Set.mem_sub.mp hw with ⟨y, hy, Lx, hx_im, hw_eq⟩
      rcases hx_im with ⟨x, hx, rfl⟩
      refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
      simpa [Ψ, hw_eq]
  have hS_subset_closureHull : S ⊆ closure (convexHull ℝ (B - L '' A)) := by
    intro w hw
    rcases Set.mem_sub.mp hw with ⟨y, hy, Lx, hx_im, hw_eq⟩
    rcases hx_im with ⟨x, hx, rfl⟩
    have hx_cl : x ∈ closure (convexHull ℝ A) := hC_subset hx
    have hy_cl : y ∈ closure (convexHull ℝ B) := hD_subset hy
    have hprod :
        (x, y) ∈ closure (convexHull ℝ A ×ˢ convexHull ℝ B) := by
      rw [closure_prod_eq]
      exact ⟨hx_cl, hy_cl⟩
    have hmaps :
        Set.MapsTo Ψ (convexHull ℝ A ×ˢ convexHull ℝ B)
          (Ψ '' (convexHull ℝ A ×ˢ convexHull ℝ B)) := by
      intro p hp'
      exact Set.mem_image_of_mem Ψ hp'
    have hw_closure : y - L x ∈ closure (Ψ '' (convexHull ℝ A ×ˢ convexHull ℝ B)) := by
      exact (Set.MapsTo.closure hmaps Ψ.continuous) hprod
    have himageHull :
        Ψ '' (convexHull ℝ A ×ˢ convexHull ℝ B) = convexHull ℝ (B - L '' A) := by
      calc
        Ψ '' (convexHull ℝ A ×ˢ convexHull ℝ B)
            = Ψ '' convexHull ℝ (A ×ˢ B) := by
                rw [← convexHull_prod]
        _ = convexHull ℝ (Ψ '' (A ×ˢ B)) := by
                simpa using (LinearMap.image_convexHull Ψ.toLinearMap (A ×ˢ B))
        _ = convexHull ℝ (B - L '' A) := by
                rw [hPsi_image_prod]
    simpa [himageHull, hw_eq]
      using hw_closure
  have hBA_subset_U : B - L '' A ⊆ (U : Set K) := by
    intro w hw
    have hw_cone : w ∈ cone (B - L '' A) := by
      simpa [Set.cone_def] using (ConvexCone.subset_hull (s := B - L '' A) hw)
    have hw_closed :
        w ∈ ((Submodule.span ℝ (B - L '' A)).topologicalClosure : Set K) := by
      rwa [← hcone]
    simpa [U] using hw_closed
  have hclosureHull_subset_U : closure (convexHull ℝ (B - L '' A)) ⊆ (U : Set K) := by
    apply closure_minimal
    · exact convexHull_min hBA_subset_U U.convex
    · exact Submodule.isClosed_topologicalClosure _
  have hS_subset_U : S ⊆ (U : Set K) := fun w hw ↦ hclosureHull_subset_U (hS_subset_closureHull hw)
  have hclosedSpanS_le_U :
      ((Submodule.span ℝ S).topologicalClosure : Set K) ⊆ (U : Set K) := by
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hS_subset_U)
      (Submodule.isClosed_topologicalClosure _)
  have hBA_subset_coneS : B - L '' A ⊆ cone S := by
    exact hBA_subset_S.trans (by
      simpa [Set.cone_def] using (ConvexCone.subset_hull (s := S)))
  have hconeBA_le_coneS : cone (B - L '' A) ⊆ cone S := by
    simpa [Set.cone_def] using
      (ConvexCone.hull_min (C := ConvexCone.hull ℝ S) hBA_subset_coneS)
  have hU_le_coneS : (U : Set K) ⊆ cone S := by
    intro w hw
    have hw_closed :
        w ∈ ((Submodule.span ℝ (B - L '' A)).topologicalClosure : Set K) := by
      simpa [U] using hw
    have hw_cone : w ∈ cone (B - L '' A) := by
      rw [hcone]
      exact hw_closed
    exact hconeBA_le_coneS hw_cone
  have hS_cone :
      cone S = ((Submodule.span ℝ S).topologicalClosure : Set K) := by
    apply Subset.antisymm
    · exact Set.cone_subset_closedSpan S
    · exact hclosedSpanS_le_U.trans hU_le_coneS
  -- The containment chain recovers the defining closed-span identity for `sri` at the origin.
  exact Convex.zero_mem_strongRelativeInterior_of_cone_eq_closedSpan hS_nonempty hS_convex hS_cone

/-- For nonempty convex sets `C` and `D` with `A ⊆ C ⊆ closure (convexHull ℝ A)` and
`B ⊆ D ⊆ closure (convexHull ℝ B)`, the product origin belongs to the strong relative interior
of `C ×ˢ D` minus the graph of `L` if the convex-cone hull of `B - L '' A` equals its closed
linear span. -/
theorem ContinuousLinearMap.zero_mem_sri_prod_sub_graph_of_subset_closure_convexHull
    (L : H →L[ℝ] K)
    (hC_nonempty : C.Nonempty) (hD_nonempty : D.Nonempty)
    (hC_convex : Convex ℝ C) (hD_convex : Convex ℝ D) (hAC : A ⊆ C)
    (hC_subset : C ⊆ closure (convexHull ℝ A)) (hBD : B ⊆ D)
    (hD_subset : D ⊆ closure (convexHull ℝ B))
    (hcone :
      cone (B - L '' A) =
        ((Submodule.span ℝ (B - L '' A)).topologicalClosure : Set K)) :
    (0 : H × K) ∈ sri (C ×ˢ D - (L.toLinearMap.graph : Set (H × K))) := by
  exact (zero_mem_sri_sub_image_iff_prod_sub_graph hC_nonempty hD_nonempty hC_convex hD_convex L).mp
    (zero_mem_sri_sub_image_of_subset_closure_convexHull L hC_nonempty hD_nonempty hC_convex hD_convex
      hAC hC_subset hBD hD_subset hcone)

end StrongRelativeInterior
