/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RelativeInterior.Image
public import ReasLib.Analysis.Convex.PositiveCone
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import ReasLib.Analysis.Convex.Cone.Span
import ReasLib.Analysis.InnerProductSpace.ClosedSum
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Regularity conditions for convex set differences

For nonempty convex sets `C` and `D` in real Hilbert spaces and a continuous
linear map `L`, the module gives ten sufficient conditions for the origin to
lie in the strong relative interior of `D - L '' C`. The conditions use
closed subspaces and cones, membership in the core or interior of the
difference, and intersections involving ordinary, relative, or quasirelative
interiors.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 6.
-/

public section

open Set Topology
open scoped Pointwise

universe u v

section

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [hCompleteH : CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [hCompleteK : CompleteSpace K]

/-- Ten regularity alternatives for the difference `D - L '' C` in real inner product spaces.
They use closed subspaces, a strictly positive cone, core or interior membership, or
intersections involving the interior, relative interior, or quasirelative interior.
The finite-codimensional summands and the span of the self-difference carry explicit
closedness requirements. -/
@[expose] def strongRelativeInteriorSubImageRegularity (C : Set H) (D : Set K) (L : H →L[ℝ] K) : Prop :=
  let VC : Submodule ℝ H := Submodule.span ℝ C
  let VD : Submodule ℝ K := Submodule.span ℝ D
  let S : Set K := D - L '' C
  let T : Set K := D - cone (L '' C)
  (S = (Submodule.span ℝ S : Set K) ∧
      IsClosed (((Submodule.span ℝ S : Submodule ℝ K) : Set K))) ∨
    (C = (VC : Set H) ∧
      D = (VD : Set K) ∧
        (IsClosed (((VD ⊔ VC.map L.toLinearMap : Submodule ℝ K) : Set K)) ∨
          (IsClosed (VD : Set K) ∧
            (FiniteDimensional ℝ (VC.map L.toLinearMap) ∨
              (IsClosed (((VC.map L.toLinearMap : Submodule ℝ K) : Set K)) ∧
                FiniteDimensional ℝ ((VC.map L.toLinearMap)ᗮ)))) ∨
          ((FiniteDimensional ℝ VD ∨
              (IsClosed (VD : Set K) ∧ FiniteDimensional ℝ (VDᗮ))) ∧
            IsClosed (((VC.map L.toLinearMap : Submodule ℝ K) : Set K))))) ∨
    (Set.IsPositiveCone D ∧
      T = (Submodule.span ℝ T : Set K) ∧
        IsClosed (((Submodule.span ℝ T : Submodule ℝ K) : Set K))) ∨
    (D = L '' C ∧ IsClosed (((Submodule.span ℝ (D - D) : Submodule ℝ K) : Set K))) ∨
    ((0 : K) ∈ core (D - L '' C)) ∨
    ((0 : K) ∈ interior (D - L '' C)) ∨
    ((D ∩ interior (L '' C)).Nonempty ∨ ((L '' C) ∩ interior D).Nonempty) ∨
    (FiniteDimensional ℝ K ∧ (ri D ∩ ri (L '' C)).Nonempty) ∨
    (FiniteDimensional ℝ K ∧ (ri D ∩ (L '' qri C)).Nonempty) ∨
    (FiniteDimensional ℝ H ∧ FiniteDimensional ℝ K ∧ (ri D ∩ (L '' ri C)).Nonempty)

omit hCompleteK in
/-- A closed linear subspace contains the origin in its strong relative interior. -/
private theorem zero_mem_strongRelativeInterior_of_closed_submodule (V : Submodule ℝ K)
    (hV_closed : IsClosed (V : Set K)) :
    (0 : K) ∈ sri (V : Set K) := by
  -- At the origin, the translated set is still `V`, whose cone and closed span both equal `V`.
  refine Set.mem_strongRelativeInterior_iff.mpr ⟨Submodule.zero_mem V, ?_⟩
  rw [Set.singleton_zero, sub_zero]
  rw [Set.cone_def, ConvexCone.coe_hull_submodule V, Submodule.span_eq V]
  simp [hV_closed.submodule_topologicalClosure_eq]

omit hCompleteH hCompleteK in
/-- If `C` and `D` are submodule carriers, the Minkowski difference `D - L '' C` is
the carrier of the sum of `D` and the image submodule. -/
private theorem sub_eq_sup_of_submodule_image {C : Set H} {D : Set K} {L : H →L[ℝ] K}
    {VC : Submodule ℝ H} {VD : Submodule ℝ K} (hC : C = (VC : Set H)) (hD : D = (VD : Set K)) :
    D - L '' C = ((VD ⊔ VC.map L.toLinearMap : Submodule ℝ K) : Set K) := by
  ext x
  constructor
  · rintro ⟨u, hu, v, ⟨c, hc, rfl⟩, huv⟩
    rw [hD] at hu
    rw [hC] at hc
    have hu' : u ∈ VD ⊔ VC.map L.toLinearMap := by
      exact Submodule.mem_sup.mpr ⟨u, hu, 0, by simp, by simp⟩
    have hneg' : -L c ∈ VD ⊔ VC.map L.toLinearMap := by
      refine Submodule.mem_sup.mpr ?_
      refine ⟨0, by simp, -L c, ?_, by simp⟩
      exact Submodule.neg_mem _ ⟨c, hc, rfl⟩
    have hx' : x = u + -L c := by
      simpa [sub_eq_add_neg] using huv.symm
    exact hx' ▸ (VD ⊔ VC.map L.toLinearMap).add_mem hu' hneg'
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
    rcases hv with ⟨c, hc, rfl⟩
    refine Set.mem_sub.mpr ?_
    refine ⟨u, ?_, L (-c), ?_, ?_⟩
    · rw [hD]
      exact hu
    · rw [hC]
      exact ⟨-c, Submodule.neg_mem _ hc, rfl⟩
    · simpa [sub_eq_add_neg] using huv

omit hCompleteK in
/-- Subtracting the convex-cone hull of a convex set from a strictly positive convex cone
gives a subset of the convex-cone hull of the original Minkowski difference. -/
private theorem sub_cone_subset_cone_sub_of_isCone {A D : Set K} (hA_convex : Convex ℝ A)
    (hD_convex : Convex ℝ D) (hD_cone : Set.IsPositiveCone D) :
    D - cone A ⊆ cone (D - A) := by
  let S : Set K := D - A
  have hS_convex : Convex ℝ S := by
    simpa [S] using hD_convex.sub hA_convex
  intro x hx
  rcases hx with ⟨d, hd, y, hy, rfl⟩
  rcases (mem_cone_iff_exists_pos_smul_mem hA_convex).1 hy with ⟨a, ha, ha_mem⟩
  rcases Set.mem_smul_set.mp ha_mem with ⟨u, hu, rfl⟩
  have hscaled_d : a⁻¹ • d ∈ D := by
    exact hD_cone.smul_subset (inv_pos.mpr ha) (Set.smul_mem_smul_set hd)
  have hsub_mem : a⁻¹ • d - u ∈ S := by
    exact Set.mem_sub.mpr ⟨a⁻¹ • d, hscaled_d, u, hu, rfl⟩
  -- Rescaling the translated witness recovers the original point in the cone of `D - A`.
  refine (mem_cone_iff_exists_pos_smul_mem hS_convex).2 ⟨a, ha, ?_⟩
  refine Set.mem_smul_set.mpr ⟨a⁻¹ • d - u, hsub_mem, ?_⟩
  calc
    a • (a⁻¹ • d - u)
        = a • (a⁻¹ • d) - a • u := by rw [smul_sub]
    _ = (a * a⁻¹) • d - a • u := by rw [smul_smul]
    _ = d - a • u := by simp [ha.ne']

omit hCompleteK in
/-- If `D` is a strictly positive convex cone and `D - cone A` is a closed linear subspace,
then the origin belongs to the strong relative interior of `D - A` for nonempty convex
sets `A` and `D`. -/
private theorem zero_mem_strongRelativeInterior_of_closed_subspace_sub_cone_image {A D : Set K}
    (hA_nonempty : A.Nonempty) (hD_nonempty : D.Nonempty)
    (hA_convex : Convex ℝ A) (hD_convex : Convex ℝ D) (hD_cone : Set.IsPositiveCone D)
    (hT_eq : D - cone A = (Submodule.span ℝ (D - cone A) : Set K))
    (hT_closed : IsClosed (((Submodule.span ℝ (D - cone A) : Submodule ℝ K) : Set K))) :
    (0 : K) ∈ sri (D - A) := by
  let S : Set K := D - A
  let V : Submodule ℝ K := Submodule.span ℝ (D - cone A)
  have hS_nonempty : S.Nonempty := by
    rcases hD_nonempty with ⟨d, hd⟩
    rcases hA_nonempty with ⟨a, ha⟩
    refine ⟨d - a, ?_⟩
    simpa [S] using Set.mem_sub.mpr ⟨d, hd, a, ha, rfl⟩
  have hS_convex : Convex ℝ S := by
    simpa [S] using hD_convex.sub hA_convex
  have hS_subset_T : S ⊆ D - cone A := by
    exact Set.sub_subset_sub_left (ConvexCone.subset_hull (R := ℝ) (s := A))
  have hclosedSpan_subset_T :
      (((Submodule.span ℝ S).topologicalClosure : Submodule ℝ K) : Set K) ⊆ D - cone A := by
    have hspan_le : Submodule.span ℝ S ≤ V := by
      refine Submodule.span_le.2 ?_
      intro x hx
      simpa [V] using (Submodule.subset_span (hS_subset_T hx))
    have hV_closed : IsClosed (V : Set K) := by
      simpa [V] using hT_closed
    have hclosure_le : (Submodule.span ℝ S).topologicalClosure ≤ V := by
      exact Submodule.topologicalClosure_minimal (Submodule.span ℝ S) hspan_le hV_closed
    intro x hx
    have hxV : x ∈ (V : Set K) := hclosure_le hx
    rw [hT_eq]
    simpa [V] using hxV
  have hT_subset_cone : D - cone A ⊆ cone S := by
    simpa [S] using sub_cone_subset_cone_sub_of_isCone hA_convex hD_convex hD_cone
  have hcone_eq :
      cone S = (((Submodule.span ℝ S).topologicalClosure : Submodule ℝ K) : Set K) := by
    apply Set.Subset.antisymm
    · exact ConvexCone.hull_min
        (C := (Submodule.span ℝ S).topologicalClosure.toConvexCone)
        (fun _ hx ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hx))
    · intro x hx
      exact hT_subset_cone (hclosedSpan_subset_T hx)
  exact Convex.zero_mem_strongRelativeInterior_of_cone_eq_closedSpan hS_nonempty hS_convex hcone_eq

/-- In a finite-dimensional target space, intersecting relative interiors of two nonempty
convex sets put the origin in the strong relative interior of their Minkowski difference. -/
private theorem zero_mem_strongRelativeInterior_of_nonempty_relativeInterior_inter {A D : Set K}
    (hK_finite : FiniteDimensional ℝ K) (hA_nonempty : A.Nonempty) (hD_nonempty : D.Nonempty)
    (hA_convex : Convex ℝ A) (hD_convex : Convex ℝ D)
    (hri_nonempty : (ri D ∩ ri A).Nonempty) :
    (0 : K) ∈ sri (D - A) := by
  have hsub_convex : Convex ℝ (D - A) := hD_convex.sub hA_convex
  rw [@Convex.strongRelativeInterior_eq_relativeInterior K _ _ _ _ hK_finite hsub_convex]
  rw [@Convex.relativeInterior_sub K _ _ hK_finite D A
    hD_nonempty hA_nonempty hD_convex hA_convex]
  rcases hri_nonempty with ⟨y, hyD, hyA⟩
  exact Set.mem_sub.mpr ⟨y, hyD, y, hyA, sub_self y⟩

omit hCompleteH hCompleteK in
/-- If the origin lies in the interior of `D - L '' C`, the regularity alternatives for
that difference hold. -/
theorem strongRelativeInteriorSubImageRegularity_of_zero_mem_interior {C : Set H} {D : Set K}
    (L : H →L[ℝ] K) (h : (0 : K) ∈ interior (D - L '' C)) :
    strongRelativeInteriorSubImageRegularity C D L := by
  -- Clause (vi) is one of the explicit disjuncts in the packaged regularity predicate.
  dsimp [strongRelativeInteriorSubImageRegularity]
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

include hCompleteH hCompleteK in
/-- If `C` and `D` are nonempty convex sets in real Hilbert spaces and satisfy the regularity
predicate for the continuous linear map `L`, then the origin belongs to the strong relative
interior of `D - L '' C`. -/
theorem zero_mem_strongRelativeInterior_sub_image_of_regularity
    {C : Set H} {D : Set K} (hC_nonempty : C.Nonempty) (hD_nonempty : D.Nonempty)
    (hC_convex : Convex ℝ C) (hD_convex : Convex ℝ D) (L : H →L[ℝ] K)
    (h : strongRelativeInteriorSubImageRegularity C D L) :
    (0 : K) ∈ sri (D - L '' C) := by
  let A : Set K := L '' C
  let S : Set K := D - A
  have hA_nonempty : A.Nonempty := by
    simpa [A] using Set.Nonempty.image L hC_nonempty
  have hA_convex : Convex ℝ A := by
    simpa [A] using hC_convex.linear_image L.toLinearMap
  have hS_nonempty : S.Nonempty := by
    rcases hD_nonempty with ⟨d, hd⟩
    rcases hC_nonempty with ⟨c, hc⟩
    refine ⟨d - L c, ?_⟩
    exact Set.mem_sub.mpr ⟨d, hd, L c, ⟨c, hc, rfl⟩, rfl⟩
  have hS_convex : Convex ℝ S := by
    simpa [S, A] using hD_convex.sub hA_convex
  change (0 : K) ∈ sri S
  dsimp [strongRelativeInteriorSubImageRegularity] at h
  rcases h with h1 | h
  · let V : Submodule ℝ K := Submodule.span ℝ S
    -- Branch (i): the difference is already a closed linear subspace.
    have hS_eq : S = (V : Set K) := by
      simpa [S, A, V] using h1.1
    rw [hS_eq]
    exact zero_mem_strongRelativeInterior_of_closed_submodule (V := V) h1.2
  rcases h with h2 | h
  · rcases h2 with ⟨hC_sub, hD_sub, h2⟩
    have hW_eq :
        S =
          (((Submodule.span ℝ D) ⊔ (Submodule.span ℝ C).map L.toLinearMap : Submodule ℝ K) :
            Set K) := by
      exact sub_eq_sup_of_submodule_image
        (C := C) (D := D) (L := L) (VC := Submodule.span ℝ C) (VD := Submodule.span ℝ D)
        hC_sub hD_sub
    rcases h2 with h2a | h2
    · -- Branch (ii)(a): the submodule sum is closed by assumption.
      rw [hW_eq]
      exact zero_mem_strongRelativeInterior_of_closed_submodule
        (V := (Submodule.span ℝ D) ⊔ (Submodule.span ℝ C).map L.toLinearMap) h2a
    rcases h2 with h2b | h2c
    · rcases h2b with ⟨hVD_closed, hfinite | ⟨hImage_closed, hperp⟩⟩
      · rw [hW_eq]
        exact zero_mem_strongRelativeInterior_of_closed_submodule _
          (Submodule.isClosed_sup_finiteDimensional _ _ hVD_closed (ht := hfinite))
      · rw [hW_eq]
        exact zero_mem_strongRelativeInterior_of_closed_submodule _
          (Submodule.isClosed_sup_of_finiteDimensional_orthogonal_right hImage_closed
            (hfinite := hperp))
    · rcases h2c with ⟨hfinite | ⟨hVD_closed, hperp⟩, hImage_closed⟩
      · rw [hW_eq, sup_comm]
        exact zero_mem_strongRelativeInterior_of_closed_submodule _
          (Submodule.isClosed_sup_finiteDimensional _ _ hImage_closed (ht := hfinite))
      · rw [hW_eq, sup_comm]
        exact zero_mem_strongRelativeInterior_of_closed_submodule _
          (Submodule.isClosed_sup_of_finiteDimensional_orthogonal_right hVD_closed
            (hfinite := hperp))
  rcases h with h3 | h
  · rcases h3 with ⟨hD_cone, hT_eq, hT_closed⟩
    exact zero_mem_strongRelativeInterior_of_closed_subspace_sub_cone_image
      (A := A) (D := D) hA_nonempty hD_nonempty hA_convex hD_convex hD_cone
      (by simpa [A] using hT_eq) (by simpa [A] using hT_closed)
  rcases h with h4 | h
  · rcases h4 with ⟨hDA, hspan_closed⟩
    have hS_eq : S = D - D := by
      simpa [S, A] using congrArg (fun T : Set K => D - T) hDA.symm
    have hS_symm : S = -S := by
      rw [hS_eq]
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    exact Convex.zero_mem_strongRelativeInterior_of_eq_neg_of_span_closed
      hS_nonempty hS_convex hS_symm (by simpa only [hS_eq] using hspan_closed)
  rcases h with h5 | h
  · -- Branch (v): `0 ∈ core S` forces `cone S = univ`, hence also `closedSpan S = univ`.
    rcases Set.mem_core_iff.mp h5 with ⟨h0S, hcone_univ⟩
    have hconeS_univ : cone S = (univ : Set K) := by
      simpa only [Set.singleton_zero, sub_zero] using hcone_univ
    have hcone_subset : cone S ⊆ ((Submodule.span ℝ S).topologicalClosure : Set K) :=
      ConvexCone.hull_min (C := (Submodule.span ℝ S).topologicalClosure.toConvexCone)
        (fun _ hx ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span hx))
    refine Set.mem_strongRelativeInterior_iff.mpr ⟨h0S, ?_⟩
    rw [Set.singleton_zero, sub_zero]
    exact Set.Subset.antisymm hcone_subset (hconeS_univ.symm ▸ Set.subset_univ _)
  rcases h with h6 | h
  · -- Branch (vi): nonempty interior identifies `sri` with the ordinary interior.
    have h0 : (0 : K) ∈ interior S := by simpa [S, A] using h6
    rw [← interior_eq_strongRelativeInterior_of_convex_nonempty_interior hS_convex ⟨0, h0⟩]
    simpa [S, A] using h0
  rcases h with h7 | h
  · rcases h7 with hleft | hright
    · rcases hleft with ⟨y, hyD, hyA⟩
      have h0 : (0 : K) ∈ interior S := by
        exact subset_interior_sub_right (Set.mem_sub.mpr ⟨y, hyD, y, hyA, sub_self y⟩)
      rw [← interior_eq_strongRelativeInterior_of_convex_nonempty_interior hS_convex ⟨0, h0⟩]
      simpa [S, A] using h0
    · rcases hright with ⟨y, hyA, hyD⟩
      have h0 : (0 : K) ∈ interior S := by
        exact subset_interior_sub_left (Set.mem_sub.mpr ⟨y, hyD, y, hyA, sub_self y⟩)
      rw [← interior_eq_strongRelativeInterior_of_convex_nonempty_interior hS_convex ⟨0, h0⟩]
      simpa [S, A] using h0
  rcases h with h8 | h
  · rcases h8 with ⟨hK_finite, hri_nonempty⟩
    -- Branch (viii): in finite dimension, `ri (D - A) = ri D - ri A` and `sri = ri`.
    simpa using
      zero_mem_strongRelativeInterior_of_nonempty_relativeInterior_inter
        (A := A) hK_finite hA_nonempty hD_nonempty hA_convex hD_convex hri_nonempty
  rcases h with h9 | h10
  · rcases h9 with ⟨hK_finite, hri_qri_nonempty⟩
    -- Branch (ix): rewrite `ri (L '' C)` as `L '' qri C`, then return to branch (viii).
    have hqri_nonempty : (qri C).Nonempty := by
      rcases hri_qri_nonempty with ⟨y, _, hyqri⟩
      rcases hyqri with ⟨x, hxqri, rfl⟩
      exact ⟨x, hxqri⟩
    have hri_image : ri A = L '' qri C := by
      simpa [A] using @ContinuousLinearMap.relativeInterior_image H _ _ _ K _ _ _ hK_finite C L
        hC_convex hqri_nonempty
    have hri_nonempty : (ri D ∩ ri A).Nonempty := by
      rcases hri_qri_nonempty with ⟨y, hyD, hyA⟩
      refine ⟨y, hyD, ?_⟩
      rw [hri_image]
      simpa [A] using hyA
    simpa using
      zero_mem_strongRelativeInterior_of_nonempty_relativeInterior_inter
        (A := A) hK_finite hA_nonempty hD_nonempty hA_convex hD_convex hri_nonempty
  · rcases h10 with ⟨hH_finite, hK_finite, hri_nonempty⟩
    -- Branch (x): rewrite `ri (L '' C)` as `L '' ri C`, then reuse branch (viii).
    have hri_image : ri A = L '' ri C := by
      simpa [A] using
        @ContinuousLinearMap.relativeInterior_image_of_finiteDimensional H _ _ hH_finite
          K _ _ hK_finite L C hC_nonempty hC_convex
    have hri_nonempty' : (ri D ∩ ri A).Nonempty := by
      rcases hri_nonempty with ⟨y, hyD, hyA⟩
      refine ⟨y, hyD, ?_⟩
      rw [hri_image]
      simpa [A] using hyA
    simpa using
      zero_mem_strongRelativeInterior_of_nonempty_relativeInterior_inter
        (A := A) hK_finite hA_nonempty hD_nonempty hA_convex hD_convex hri_nonempty'

end
