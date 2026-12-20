/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Sphere.Connected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import ReasLib.AlgebraicTopology.FundamentalGroup
import ReasLib.AlgebraicTopology.FundamentalGroup.VanKampen

/-!
# Simple connectedness of spheres

The bundled sphere `TopCat.sphere n` is simply connected when `2 ≤ n`.
The proof covers the Euclidean unit sphere by the complements of two antipodal
points. Stereographic projection identifies each complement with Euclidean space
and their intersection with Euclidean space minus the origin, which is path connected
in dimension at least two. The van Kampen surjectivity theorem then gives triviality
of the fundamental group.
-/

public section

noncomputable section

open scoped TopCat EuclideanSpace

universe u

namespace TopCat.sphere

/-- The concrete model of `S^n` is the unit sphere in `ℝ^(n+1)`. -/
private abbrev SphereModel (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The last coordinate unit vector lies on the concrete sphere model. -/
private theorem northPole_mem (n : ℕ) :
    EuclideanSpace.single (Fin.last n) (1 : ℝ) ∈ SphereModel n := by
  -- The chosen vector has norm one, so it belongs to the unit sphere.
  simp [SphereModel]

/-- The last coordinate unit vector, viewed as the north pole of the sphere. -/
private def northPole (n : ℕ) : SphereModel n :=
  ⟨EuclideanSpace.single (Fin.last n) (1 : ℝ), northPole_mem n⟩

/-- Stereographic projection identifies the complement of a pole with Euclidean space. -/
private def puncturedHomeomorphEuclidean (n : ℕ) (v : SphereModel n) :
    ({v}ᶜ : Set (SphereModel n)) ≃ₜ EuclideanSpace ℝ (Fin n) := by
  -- Rewrite the source and target of `stereographic'` into the concrete punctured-sphere chart.
  let e : ({v}ᶜ : Set (SphereModel n)) ≃ₜ
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
    have hsource : (stereographic' n v).source = {v}ᶜ := stereographic'_source v
    have htarget : (stereographic' n v).target = Set.univ := stereographic'_target v
    rw [← hsource, ← htarget]
    exact (stereographic' n v).toHomeomorphSourceTarget
  exact e.trans (Homeomorph.Set.univ _)

/-- The sphere with one point removed is contractible because it is
homeomorphic to Euclidean space. -/
private theorem puncturedContractible (n : ℕ) (v : SphereModel n) :
    ContractibleSpace ({v}ᶜ : Set (SphereModel n)) := by
  -- Transport contractibility across the stereographic homeomorphism.
  exact (puncturedHomeomorphEuclidean n v).contractibleSpace

/-- The stereographic chart with pole `v` sends the antipode `-v` to the origin. -/
private theorem stereographicAntipode_eq_zero (n : ℕ) (v : SphereModel n) :
    stereographic' n v (-v) = 0 := by
  rw [stereographic', OpenPartialHomeomorph.trans_apply, stereographic_apply_neg]
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr.map_zero

/-- Removing a point and its antipode from the sphere gives a space homeomorphic to
Euclidean space with the origin removed. -/
private def doublePuncturedHomeomorph
    (n : ℕ) (v : SphereModel n) :
    ({v}ᶜ ∩ {-v}ᶜ : Set (SphereModel n)) ≃ₜ
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  let e := stereographic' n v
  have hs :
      ({v}ᶜ ∩ {-v}ᶜ : Set (SphereModel n)) ⊆ e.source := by
    -- The double-punctured set is contained in the source complement `{v}ᶜ`.
    intro x hx
    rw [stereographic'_source]
    exact hx.1
  have himage :
      e '' ({v}ᶜ ∩ {-v}ᶜ : Set (SphereModel n)) =
        ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hzero
      have hvsource : (-v : SphereModel n) ∈ e.source := by
        rw [stereographic'_source]
        simpa [eq_comm] using (ne_neg_of_mem_unit_sphere ℝ v)
      have hxeq : x = -v := by
        have hxsource : x ∈ e.source := by
          rw [stereographic'_source]
          exact hx.1
        calc
          x = e.symm (e x) := by
            exact (e.left_inv hxsource).symm
          _ = e.symm 0 := by rw [hzero]
          _ = -v := by
            rw [← stereographicAntipode_eq_zero n v]
            exact e.left_inv hvsource
      exact hx.2 hxeq
    · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hy
      have hytarget : y ∈ e.target := by
        rw [stereographic'_target]
        simp
      have hsrc : e.symm y ∈ e.source := e.map_target hytarget
      have hneq_v : e.symm y ≠ v := by
        rw [stereographic'_source] at hsrc
        exact hsrc
      have hmap : e (e.symm y) = y := e.right_inv hytarget
      refine ⟨e.symm y, ⟨hneq_v, ?_⟩, hmap⟩
      intro hxneg
      have hyzero : y = 0 := by
        calc
          y = e (e.symm y) := hmap.symm
          _ = e (-v) := by rw [hxneg]
          _ = 0 := stereographicAntipode_eq_zero n v
      exact hy hyzero
  -- Restrict the stereographic chart to the complement of the antipode.
  exact e.homeomorphOfImageSubsetSource hs himage

/-- The overlap of the two antipodal puncture charts is path connected when `2 ≤ n`. -/
private theorem overlapPathConnected_of_two_le {n : ℕ} (hn : 2 ≤ n) (v : SphereModel n) :
    PathConnectedSpace ({v}ᶜ ∩ {-v}ᶜ : Set (SphereModel n)) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    have hnat : 1 < n := by omega
    simpa only [Nat.cast_one] using
      (Nat.cast_lt.mpr hnat : (↑(1 : ℕ) : Cardinal) < (n : Cardinal))
  have htarget :
      IsPathConnected ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  let e := (doublePuncturedHomeomorph n v).symm
  exact @Function.Surjective.pathConnectedSpace _ _ _ _
    (isPathConnected_iff_pathConnectedSpace.mp htarget) e e.surjective e.continuous

/-- The unit sphere in Euclidean space is simply connected when its dimension is at least two.
Its two contractible antipodal puncture charts cover it and have path-connected overlap. -/
private theorem modelSimplyConnected_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (SphereModel n) := by
  let v : SphereModel n := northPole n
  let U : TopologicalSpace.Opens (TopCat.of (SphereModel n)) := ⟨{v}ᶜ, isOpen_compl_singleton⟩
  let V : TopologicalSpace.Opens (TopCat.of (SphereModel n)) := ⟨{-v}ᶜ, isOpen_compl_singleton⟩
  have hU : ContractibleSpace U := puncturedContractible n v
  have hV : ContractibleSpace V := puncturedContractible n (-v)
  obtain ⟨hUPath, hUSubsingleton⟩ := SimplyConnectedSpace.iff_pathConnected_subsingleton.mp
    (@SimplyConnectedSpace.ofContractible U _ hU)
  have hVSimply : SimplyConnectedSpace V := @SimplyConnectedSpace.ofContractible V _ hV
  have hOverlap : PathConnectedSpace ↥(U ⊓ V) := overlapPathConnected_of_two_le hn v
  let e : TopCat.sphere.{0} n ≃ₜ SphereModel n := Homeomorph.ulift
  have hPath : PathConnectedSpace (SphereModel n) :=
    @Function.Surjective.pathConnectedSpace _ _ _ _
      (pathConnectedSpace_of_two_le hn) e e.surjective e.continuous
  have hcover : U ⊔ V = ⊤ := by
    -- No sphere point can equal both poles, so their complements cover.
    apply top_unique
    intro x _
    change x ≠ v ∨ x ≠ -v
    by_cases hx : x = v
    · subst x
      exact Or.inr (ne_neg_of_mem_unit_sphere ℝ v)
    · exact Or.inl hx
  obtain ⟨x⟩ := hOverlap.nonempty
  have hsurj :
      Function.Surjective (FundamentalGroup.map (TopologicalSpace.Opens.inclusion' U).hom
        ⟨x.1, x.2.1⟩) :=
    @fundamental_group_left_to_union_surjective _ _ U V hcover x.1 x.2.1 x.2.2
      hUPath hOverlap hVSimply
  have hsub : Subsingleton (FundamentalGroup (SphereModel n) x.1) := by
    -- Every based loop class comes from the contractible left chart.
    refine ⟨fun γ δ ↦ ?_⟩
    rcases hsurj γ with ⟨γU, rfl⟩
    rcases hsurj δ with ⟨δU, rfl⟩
    exact congrArg
      (FundamentalGroup.map (TopologicalSpace.Opens.inclusion' U).hom ⟨x.1, x.2.1⟩)
      (@Subsingleton.elim _ (hUSubsingleton ⟨x.1, x.2.1⟩) γU δU)
  refine SimplyConnectedSpace.iff_pathConnected_subsingleton.mpr ⟨hPath, fun y ↦ ?_⟩
  let basepointEquiv :=
    @FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _ x.1 y hPath
  exact ⟨fun γ δ ↦ basepointEquiv.symm.injective (@Subsingleton.elim _ hsub _ _)⟩

/-- The bundled sphere `𝕊 n` is simply connected when `2 ≤ n`. -/
theorem simplyConnectedSpace_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (TopCat.sphere.{u} n) := by
  let e : TopCat.sphere.{u} n ≃ₜ SphereModel n := Homeomorph.ulift
  exact e.toHomotopyEquiv.simplyConnectedSpace (hY := modelSimplyConnected_of_two_le hn)

end TopCat.sphere
