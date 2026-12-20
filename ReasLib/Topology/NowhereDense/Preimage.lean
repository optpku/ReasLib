/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Topology/NowhereDense/Local.lean
  StacksCore/Topology/NowhereDense/OpenMap.lean
-/

module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Maps.Basic

/-! # Locality and inverse images of nowhere dense sets -/

@[expose] public section

/-- **Stacks 03HP.** Nowhere density is local on open covers: if `{U i}` is an open cover of `X`
and `T ∩ U i` (encoded as the preimage of `T` under the inclusion `U i → X`) is nowhere dense in
the subspace `U i` for every `i`, then `T` is nowhere dense in `X`. -/
@[stacks 03HP]
theorem IsNowhereDense.of_isOpenCover
    {X : Type*} [TopologicalSpace X]
    {ι : Type*} (U : ι → Set X)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_cover : ⋃ i, U i = Set.univ)
    (T : Set X)
    (hT_local : ∀ i, IsNowhereDense ((Subtype.val : U i → X) ⁻¹' T)) :
    IsNowhereDense T := by
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨i, hxU⟩ := Set.iUnion_eq_univ_iff.mp hU_cover x
  have hmap := (hU_open i).isOpenMap_subtype_val
  have hlift : (⟨x, hxU⟩ : U i) ∈ interior (closure ((Subtype.val : U i → X) ⁻¹' T)) := by
    rw [← hmap.preimage_closure_eq_closure_preimage continuous_subtype_val,
      ← hmap.preimage_interior_eq_interior_preimage continuous_subtype_val]
    exact hx
  exact absurd hlift (hT_local i ▸ Set.notMem_empty _)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Stacks 03HR** (part 1). If `f : X → Y` is a continuous open map and `T ⊆ Y` is closed
nowhere dense, then `f⁻¹(T)` is closed nowhere dense in `X`. -/
@[stacks 03HR "(1)"]
theorem IsOpenMap.isClosed_isNowhereDense_preimage
    (f : X → Y) (hfc : Continuous f) (hfo : IsOpenMap f)
    (T : Set Y) (hT_closed : IsClosed T) (hT : IsNowhereDense T) :
    IsClosed (f ⁻¹' T) ∧ IsNowhereDense (f ⁻¹' T) := by
  have hT_compl := isClosed_isNowhereDense_iff_compl.mp ⟨hT_closed, hT⟩
  rw [isClosed_isNowhereDense_iff_compl]
  simpa only [Set.preimage_compl] using
    And.intro (hT_compl.1.preimage hfc) (hT_compl.2.preimage hfo)

/-- **Stacks 03HR** (part 2). If `f : X → Y` is a surjective continuous open map, then `T ⊆ Y` is
closed nowhere dense if and only if `f⁻¹(T)` is closed nowhere dense in `X`. -/
@[stacks 03HR "(2)"]
theorem IsOpenMap.isClosed_isNowhereDense_preimage_iff
    (f : X → Y) (hfc : Continuous f) (hfo : IsOpenMap f) (hfs : Function.Surjective f)
    (T : Set Y) :
    (IsClosed T ∧ IsNowhereDense T) ↔
      (IsClosed (f ⁻¹' T) ∧ IsNowhereDense (f ⁻¹' T)) := by
  refine ⟨fun hT ↦ IsOpenMap.isClosed_isNowhereDense_preimage f hfc hfo T hT.1 hT.2,
    fun hT ↦ ?_⟩
  rw [isClosed_isNowhereDense_iff_compl] at hT ⊢
  simp only [← Set.preimage_compl] at hT
  refine ⟨(hfo.isQuotientMap hfc hfs).isCoinducing.isOpen_preimage.mp hT.1, ?_⟩
  simpa only [hfs.image_preimage] using hfs.denseRange.dense_image hfc hT.2
