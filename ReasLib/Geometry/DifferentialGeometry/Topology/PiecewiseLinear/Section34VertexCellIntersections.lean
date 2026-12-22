/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow
Source: https://github.com/qinz1yang/differential-geometry
-/
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Section34IncidentEdges
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Section34EdgeEnds
import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.Section34SplitDisksDisjoint

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

theorem Section34CutFrame.exists_edge_of_vertex_intersection
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {w w' : Section34VertexIndex 𝒦 𝒦'}
    (hne : w ≠ w') (hmeet : (src (.vertexBall w) ∩ src (.vertexBall w')).Nonempty) :
    ∃ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 ∧ w'.1 ⊆ e.1 := by
  obtain ⟨-, -, -, -, -, hinter, -, -, -, -, hmark, -, hedge, -, -, -, -, -, -, -, -,
    hvertexEdge, -⟩ := id hcut
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp ((hinter (.vertexBall w) (.vertexBall w')).subset hx)
  have hkw : src k ⊆ src (.vertexBall w) := hk.1
  have hkw' : src k ⊆ src (.vertexBall w') := hk.2
  cases k with
  | vertexBall v =>
    have hvw := Section34Label.vertexBall.inj
      (Internal.eq_of_source_subset_of_dim_le hcut hkw le_rfl)
    have hvw' := Section34Label.vertexBall.inj
      (Internal.eq_of_source_subset_of_dim_le hcut hkw' le_rfl)
    exact (hne (hvw.symm.trans hvw')).elim
  | tetraBall t =>
    have he := Internal.eq_of_source_subset_of_dim_le hcut hkw le_rfl
    cases he
  | splitDisk e =>
    exact ⟨e, hvertexEdge w e ⟨x, hx.1, hxk⟩, hvertexEdge w' e ⟨x, hx.2, hxk⟩⟩
  | faceDisk s =>
    exact (Internal.not_faceDisk_subset_vertexBall hcut s w hkw).elim
  | patch p =>
    exact (hne ((Internal.patch_vertex_eq hcut p w hkw).symm.trans
      (Internal.patch_vertex_eq hcut p w' hkw'))).elim
  | faceArc a =>
    exact (hne ((Internal.faceArc_vertex_eq hcut a w hkw).symm.trans
      (Internal.faceArc_vertex_eq hcut a w' hkw'))).elim
  | edgeArc i =>
    have hxD : x ∈ src (.splitDisk i.1.2) := by
      rw [hedge i] at hxk
      exact hxk.2
    exact ⟨i.1.2, hvertexEdge w i.1.2 ⟨x, hx.1, hxD⟩,
      hvertexEdge w' i.1.2 ⟨x, hx.2, hxD⟩⟩
  | markedPoint p =>
    have hxD : x ∈ src (.splitDisk p.1.2) := by
      rw [hmark p] at hxk
      exact hxk.1
    exact ⟨p.1.2, hvertexEdge w p.1.2 ⟨x, hx.1, hxD⟩,
      hvertexEdge w' p.1.2 ⟨x, hx.2, hxD⟩⟩

theorem section34_vertex_cells_intersection_of_ne
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    {w w' : Section34VertexIndex 𝒦 𝒦'} (hne : w ≠ w')
    (hmeet : (src (.vertexBall w) ∩ src (.vertexBall w')).Nonempty) :
    ∃ e : Section34EdgeIndex 𝒦 𝒦',
      ((w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) ∧
      src (.vertexBall w) ∩ src (.vertexBall w') = src (.splitDisk e) := by
  obtain ⟨e, hw, hw'⟩ := hcut.exists_edge_of_vertex_intersection hne hmeet
  have hwends := eq_or_eq_of_section34VertexIndex_subset e (hends e).1 hw
  have hwends' := eq_or_eq_of_section34VertexIndex_subset e (hends e).1 hw'
  rcases hwends with rfl | rfl <;> rcases hwends' with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨e, Or.inl ⟨rfl, rfl⟩, (hends e).2.symm⟩
  · exact ⟨e, Or.inr ⟨rfl, rfl⟩, (inter_comm _ _).trans (hends e).2.symm⟩
  · exact (hne rfl).elim

theorem section34_vertex_cells_disjoint_of_nonadjacent
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    {w w' : Section34VertexIndex 𝒦 𝒦'} (hne : w ≠ w')
    (hnadj : ¬ ∃ e : Section34EdgeIndex 𝒦 𝒦',
      (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1)) :
    Disjoint (src (.vertexBall w)) (src (.vertexBall w')) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨e, he, -⟩ := section34_vertex_cells_intersection_of_ne hcut ends hends hne ⟨x, hx, hx'⟩
  exact hnadj ⟨e, he⟩

theorem section34_vertex_cells_triple_inter_eq_empty
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    {w₀ w₁ w₂ : Section34VertexIndex 𝒦 𝒦'} (h₀₁ : w₀ ≠ w₁) (h₀₂ : w₀ ≠ w₂)
    (h₁₂ : w₁ ≠ w₂) :
    src (.vertexBall w₀) ∩ src (.vertexBall w₁) ∩ src (.vertexBall w₂) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨e, he, heq⟩ := section34_vertex_cells_intersection_of_ne hcut ends hends h₀₁
    ⟨x, hx.1.1, hx.1.2⟩
  obtain ⟨f, hf, hfq⟩ := section34_vertex_cells_intersection_of_ne hcut ends hends h₀₂
    ⟨x, hx.1.1, hx.2⟩
  have hef : e = f := by
    by_contra hne
    exact Set.disjoint_left.mp (section34_splitDisks_disjoint hcut hne)
      (heq.subset hx.1) (hfq.subset ⟨hx.1.1, hx.2⟩)
  subst f
  apply h₁₂
  rcases he with ⟨he₀, he₁⟩ | ⟨he₀, he₁⟩ <;>
    rcases hf with ⟨hf₀, hf₁⟩ | ⟨hf₀, hf₁⟩ <;> simp_all

theorem section34_graph_subset_vertex_interiors_union_splitDisks [T2Space M]
    (hU : IsOpen U) (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (section34CutNeighborhood src) (graphSkeletonSpace 𝒦) U) :
    graphSkeletonSpace 𝒦 ⊆ (⋃ w, interior (src (.vertexBall w))) ∪ ⋃ e, src (.splitDisk e) := by
  obtain ⟨-, -, -, hcell, -, -, -, hLF, -⟩ := id hcut
  obtain ⟨ends, hends⟩ := exists_section34_edge_ends hcut
  let F : Section34VertexIndex 𝒦 𝒦' → Set U := fun w => Subtype.val ⁻¹' src (.vertexBall w)
  have hF : LocallyFinite F := by
    have hl : LocallyFinite (fun l : Section34CutLabelOf 𝒦 𝒦' =>
        (Subtype.val : U → M) ⁻¹' src l) := by
      intro x
      obtain ⟨V, hV, hfin⟩ := hLF x x.2
      refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hV, hfin.subset ?_⟩
      rintro l ⟨y, hyl, hyV⟩
      exact ⟨y, hyl, hyV⟩
    exact hl.comp_injective (fun _ _ heq => Section34Label.vertexBall.inj heq)
  have hFc (w) : IsClosed (F w) :=
    (hcell (.vertexBall w)).isCompact.isClosed.preimage continuous_subtype_val
  have hgraphI : graphSkeletonSpace 𝒦 ⊆ interior (section34CutNeighborhood src) :=
    subset_interior_iff_mem_nhdsSet.mpr hN.mem_nhdsSet
  intro x hx
  by_cases hxD : x ∈ ⋃ e, src (.splitDisk e)
  · exact Or.inr hxD
  · obtain ⟨w, hxw⟩ := mem_iUnion.mp (interior_subset (hgraphI hx))
    have huniq (v) (hxv : x ∈ src (.vertexBall v)) : v = w := by
      by_contra hvw
      obtain ⟨e, -, heq⟩ := section34_vertex_cells_intersection_of_ne hcut ends
        (fun e => (hends e).2) hvw ⟨x, hxv, hxw⟩
      exact hxD (mem_iUnion.mpr ⟨e, heq.subset ⟨hxv, hxw⟩⟩)
    let J := {v : Section34VertexIndex 𝒦 𝒦' // v ≠ w}
    let B : Set U := ⋃ v : J, F v.1
    have hB : IsClosed B := (hF.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun v => hFc v.1)
    let V : Set M := Subtype.val '' Bᶜ
    have hV : IsOpen V := hU.isOpenMap_subtype_val _ hB.isOpen_compl
    have hxV : x ∈ V := by
      refine ⟨⟨x, hN.subset (interior_subset (hgraphI hx))⟩, ?_, rfl⟩
      intro hxB
      obtain ⟨v, hxv⟩ := mem_iUnion.mp hxB
      exact v.2 (huniq v.1 hxv)
    have hVC : V ∩ interior (section34CutNeighborhood src) ⊆ src (.vertexBall w) := by
      rintro y ⟨⟨z, hz, rfl⟩, hyN⟩
      obtain ⟨v, hv⟩ := mem_iUnion.mp (interior_subset hyN)
      by_cases hvw : v = w
      · exact hvw ▸ hv
      · exact (hz (mem_iUnion.mpr ⟨⟨v, hvw⟩, hv⟩)).elim
    exact Or.inl (mem_iUnion.mpr ⟨w,
      interior_maximal hVC (hV.inter isOpen_interior) ⟨hxV, hgraphI hx⟩⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
