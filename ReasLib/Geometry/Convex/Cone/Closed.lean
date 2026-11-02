/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import ReasLib.Geometry.Convex.Cone.Caratheodory
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Basic

@[expose] public section
noncomputable section
open Set Finset

private lemma nonnegative_coefficients_image {κ E:Type*} [Fintype κ]
    [AddCommGroup E] [Module ℝ E] (V:κ→E) :
    (Fintype.linearCombination ℝ V) '' Ici (0:κ→ℝ) =
      (PointedCone.hull ℝ (Set.range V):Set E) := by
  ext y
  change y∈(Fintype.linearCombination ℝ V) '' Ici (0:κ→ℝ) ↔
    y∈Submodule.span {r:ℝ // 0≤r} (Set.range V)
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨fun i=>(⟨c i,hc i⟩:{r:ℝ // 0≤r}),rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨fun i=>(c i:ℝ),fun i=>(c i).property,rfl⟩

private lemma isClosed_hull_range_of_linearIndependent {κ E:Type*} [Fintype κ]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (V:κ→E) (hi:LinearIndependent ℝ V) :
    IsClosed (PointedCone.hull ℝ (Set.range V):Set E) := by
  rw [←nonnegative_coefficients_image V]
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)).isClosedMap _ isClosed_Ici

/-- Every finitely generated real pointed cone is closed in a Hausdorff topological
vector space. The ambient space need not be normed, complete, or finite dimensional. -/
theorem PointedCone.isClosed_hull_finset_image {ι E:Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (s:Finset ι) (V:ι→E) :
    IsClosed (PointedCone.hull ℝ (V '' (s:Set ι)):Set E) := by
  classical
  let I : Finset (Finset ι) := s.powerset.filter (fun τ:Finset ι=>LinearIndependent ℝ (fun i:τ=>V i))
  have hu : (PointedCone.hull ℝ (V '' (s:Set ι)):Set E) =
      ⋃τ∈I,(PointedCone.hull ℝ (V '' (τ:Set ι)):Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨τ,hτ,hxτ,hi,hmin⟩ := PointedCone.exists_minimal_linearIndependent s V hx
      exact mem_iUnion.mpr ⟨τ,mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hτ,hi⟩,hxτ⟩⟩
    · intro hx
      obtain ⟨τ,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hτ,hxτ⟩ := mem_iUnion.mp hx
      have hs : (τ:Set ι)⊆(s:Set ι) := mem_powerset.mp (mem_filter.mp hτ).1
      exact Submodule.span_mono (Set.image_mono hs) hxτ
  rw [hu]
  apply isClosed_biUnion_finset
  intro τ hτ
  have hi : LinearIndependent ℝ (fun i:τ=>V i) := (mem_filter.mp hτ).2
  simpa only [Set.image_eq_range] using!
    isClosed_hull_range_of_linearIndependent (fun i:τ=>V i) hi
