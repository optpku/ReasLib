/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Path-connected evenly covered neighborhoods

A fundamental neighborhood of a base point is an open, path-connected
neighborhood over which the covering is the projection from a product with
the discrete fiber. A smaller open, path-connected neighborhood of the same
point inherits the trivialization.

`IsPathConnectedCoveringMap` requires surjectivity and a fundamental
neighborhood at each base point. Every surjective covering of a locally
path-connected base satisfies this condition. The total space of such a
covering is locally path-connected.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 3.1.
-/

@[expose] public section

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- A point of the base has a path-connected evenly covered neighborhood when the map is evenly
covered in the sense of `IsEvenlyCovered`, and the chosen evenly covered neighborhood can be taken
to be path-connected. -/
def IsPathConnectedEvenlyCovered (p : E → B) (b : B) : Prop :=
  DiscreteTopology (p ⁻¹' {b}) ∧
    ∃ V : Set B, b ∈ V ∧ IsOpen V ∧ IsPathConnected V ∧ IsOpen (p ⁻¹' V) ∧
      ∃ H : p ⁻¹' V ≃ₜ V × (p ⁻¹' {b}), ∀ e, (H e).1.1 = p e

namespace IsPathConnectedEvenlyCovered

variable {p : E → B} {b : B}

/-- Forgetting path connectedness turns a path-connected evenly covered neighborhood into an
ordinary evenly covered neighborhood. -/
theorem isEvenlyCovered (hb : IsPathConnectedEvenlyCovered p b) :
    IsEvenlyCovered p b (p ⁻¹' {b}) := by
  rcases hb with ⟨hdiscrete, V, hbV, hVOpen, _hVPathConnected, hpVOpen, H, hH⟩
  exact ⟨hdiscrete, V, hbV, hVOpen, hpVOpen, H, hH⟩

end IsPathConnectedEvenlyCovered

/-- For a map `p : E → B` from the total space `E` to the base space `B`, a fundamental
neighborhood of `b` is an open, path-connected set `V` containing `b` with open preimage.
The fiber `p ⁻¹' {b}` is discrete, and a homeomorphism from `p ⁻¹' V` to
`V × (p ⁻¹' {b})` identifies `p` over `V` with the first projection. -/
def IsFundamentalNeighborhood (p : E → B) (b : B) (V : Set B) : Prop :=
  DiscreteTopology (p ⁻¹' {b}) ∧
    b ∈ V ∧ IsOpen V ∧ IsPathConnected V ∧ IsOpen (p ⁻¹' V) ∧
    ∃ H : p ⁻¹' V ≃ₜ V × (p ⁻¹' {b}), ∀ e, (H e).1.1 = p e

namespace IsFundamentalNeighborhood

variable {p : E → B} {b : B} {V : Set B}

/-- A fundamental neighborhood supplies the chosen witness for
`IsPathConnectedEvenlyCovered p b`. -/
theorem isPathConnectedEvenlyCovered (hV : IsFundamentalNeighborhood p b V) :
    IsPathConnectedEvenlyCovered p b := by
  rcases hV with ⟨hdiscrete, hbV, hVOpen, hVPathConnected, hpVOpen, H, hH⟩
  exact ⟨hdiscrete, V, hbV, hVOpen, hVPathConnected, hpVOpen, H, hH⟩

/-- A fundamental neighborhood is, in particular, an evenly covered neighborhood with fiber
`p ⁻¹' {b}`. -/
theorem isEvenlyCovered (hV : IsFundamentalNeighborhood p b V) :
    IsEvenlyCovered p b (p ⁻¹' {b}) :=
  hV.isPathConnectedEvenlyCovered.isEvenlyCovered

/-- A point has a path-connected evenly covered neighborhood exactly when it admits some
fundamental neighborhood. -/
theorem exists_iff : IsPathConnectedEvenlyCovered p b ↔ ∃ V, IsFundamentalNeighborhood p b V := by
  constructor
  · rintro ⟨hdiscrete, V, hbV, hVOpen, hVPathConnected, hpVOpen, H, hH⟩
    exact ⟨V, hdiscrete, hbV, hVOpen, hVPathConnected, hpVOpen, H, hH⟩
  · rintro ⟨V, hV⟩
    exact hV.isPathConnectedEvenlyCovered

/-- An open, path-connected subset of a fundamental neighborhood that contains the same
basepoint is again a fundamental neighborhood, with the same fiber. -/
-- We restrict the given local trivialization from `U` to `V` by first rewriting the relevant
-- source as a subtype of `p ⁻¹' U`, then restricting the homeomorphism, and finally re-associating
-- the codomain as `V × (p ⁻¹' {b})`.
theorem restrict {U : Set B}
    (hU : IsFundamentalNeighborhood p b U) (hVU : V ⊆ U) (hbV : b ∈ V)
    (hVOpen : IsOpen V) (hVPath : IsPathConnected V) :
    IsFundamentalNeighborhood p b V := by
  rcases hU with ⟨hdisc, _, _, _, hpreUOpen, H, hH⟩
  let e₀ : p ⁻¹' V ≃ₜ { x : p ⁻¹' U // p x.1 ∈ V } :=
    { toFun := fun x ↦ ⟨⟨x.1, hVU x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        cases x
        rfl
      continuous_toFun := by
        fun_prop
      continuous_invFun := by
        fun_prop }
  let e₁ :
      { x : p ⁻¹' U // p x.1 ∈ V } ≃ₜ
        { y : U × (p ⁻¹' ({b} : Set B)) // y.1.1 ∈ V } :=
    H.subtype fun x ↦ by
      simp [hH x]
  let e₂ :
      { y : U × (p ⁻¹' ({b} : Set B)) // y.1.1 ∈ V } ≃ₜ
        V × (p ⁻¹' ({b} : Set B)) :=
    { toFun := fun y ↦ (⟨y.1.1.1, y.2⟩, y.1.2)
      invFun := fun y ↦ ⟨((⟨y.1.1, hVU y.1.2⟩ : U), y.2), y.1.2⟩
      left_inv := by
        intro y
        cases y
        rfl
      right_inv := by
        intro y
        cases y
        rfl
      continuous_toFun := by
        fun_prop
      continuous_invFun := by
        fun_prop }
  refine ⟨hdisc, hbV, hVOpen, hVPath, ?_, e₀.trans (e₁.trans e₂), ?_⟩
  · let S : Set (p ⁻¹' U) := { x | (H x).1.1 ∈ V }
    have hSOpen : IsOpen S := by
      have hcont₁ : Continuous fun x : p ⁻¹' U ↦ (H x).1 := by
        change Continuous (fun x : p ⁻¹' U ↦ Prod.fst (H x))
        exact continuous_fst.comp H.continuous
      have hcont : Continuous fun x : p ⁻¹' U ↦ (H x).1.1 :=
        continuous_subtype_val.comp hcont₁
      exact hVOpen.preimage hcont
    have hSV : Subtype.val '' S = p ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [S, hH y] using hy
      · intro hx
        refine ⟨⟨x, hVU hx⟩, ?_, rfl⟩
        simpa [S, hH ⟨x, hVU hx⟩] using hx
    simpa [hSV] using IsOpen.isOpenMap_subtype_val hpreUOpen S hSOpen
  · intro x
    simpa [e₀, e₁, e₂] using hH ⟨x.1, hVU x.2⟩

end IsFundamentalNeighborhood

/-- A path-connected covering map is surjective and every point of the base has a
path-connected evenly covered neighborhood. -/
def IsPathConnectedCoveringMap (p : E → B) : Prop :=
  Function.Surjective p ∧ ∀ b : B, IsPathConnectedEvenlyCovered p b

namespace IsPathConnectedCoveringMap

variable {p : E → B}

/-- A path-connected covering map is surjective. -/
theorem surjective (hp : IsPathConnectedCoveringMap p) : Function.Surjective p := hp.1

/-- A path-connected covering map is a covering map in the sense of `IsCoveringMap`. -/
theorem isCoveringMap (hp : IsPathConnectedCoveringMap p) : IsCoveringMap p := by
  intro b
  exact (hp.2 b).isEvenlyCovered

end IsPathConnectedCoveringMap

namespace IsCoveringMap

variable {p : E → B} [LocallyPathConnectedSpace B]

/-- In a locally path-connected base, a surjective covering map has path-connected evenly covered
neighborhoods at every point of the base. -/
theorem isPathConnectedCoveringMap (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) : IsPathConnectedCoveringMap p := by
  refine ⟨hsurj, fun b ↦ ?_⟩
  have hpb := hp b
  have hbFiber : Nonempty (p ⁻¹' ({b} : Set B)) := by
    rcases hsurj b with ⟨e, rfl⟩
    exact ⟨⟨e, rfl⟩⟩
  let t : Bundle.Trivialization (p ⁻¹' ({b} : Set B)) p := hpb.toTrivialization
  have hbBase : b ∈ t.baseSet := hpb.mem_toTrivialization_baseSet
  let V : Set B := pathComponentIn t.baseSet b
  have hVBase : V ⊆ t.baseSet := pathComponentIn_subset
  have hbV : b ∈ V := mem_pathComponentIn_self hbBase
  have hVOpen : IsOpen V := t.open_baseSet.pathComponentIn b
  have hVPath : IsPathConnected V := isPathConnected_pathComponentIn hbBase
  refine ⟨hpb.discreteTopology_fiber, V, hbV, hVOpen, hVPath,
    hVOpen.preimage hp.continuous, t.preimageHomeomorph hVBase, ?_⟩
  intro e
  simp only [Bundle.Trivialization.preimageHomeomorph_apply]

end IsCoveringMap

/-- A path-connected covering over a locally path-connected base has
locally path-connected total space. -/
theorem IsPathConnectedCoveringMap.locallyPathConnectedSpace_totalSpace
    {Y : Type u} [TopologicalSpace Y] {q : Y → B}
    [LocallyPathConnectedSpace B] (hq : IsPathConnectedCoveringMap q) :
    LocallyPathConnectedSpace Y := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro y u hu hyu
  rcases hq.2 (q y) with
    ⟨hdisc, V, hyV, hVOpen, hVPath, hpreVOpen, T, hT⟩
  let yV : q ⁻¹' V := ⟨y, hyV⟩
  let ξ₀ : q ⁻¹' ({q y} : Set B) := (T yV).2
  let sheetMap : V → Y := fun v ↦ (T.symm (v, ξ₀)).1
  have hProdOpenEmbedding :
      Topology.IsOpenEmbedding
        ((fun v : V ↦ (v, ξ₀)) : V → V × (q ⁻¹' ({q y} : Set B))) := by
    have hRangeOpen :
        IsOpen
          (Set.range
            (((fun v : V ↦ (v, ξ₀)) : V → V × (q ⁻¹' ({q y} : Set B))))) := by
      have hRange :
          Set.range
              (((fun v : V ↦ (v, ξ₀)) : V → V × (q ⁻¹' ({q y} : Set B)))) =
            Set.univ ×ˢ ({ξ₀} : Set (q ⁻¹' ({q y} : Set B))) := by
        ext x
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨Set.mem_univ _, rfl⟩
        · rintro ⟨-, hx⟩
          rcases x with ⟨v, ξ⟩
          simp at hx
          cases hx
          exact ⟨v, rfl⟩
      rw [hRange]
      simpa using
        (isOpen_univ.prod
          (show IsOpen ({ξ₀} : Set (q ⁻¹' ({q y} : Set B))) from isOpen_discrete _))
    exact ⟨isEmbedding_prodMkLeft ξ₀, hRangeOpen⟩
  have hSheetOpenEmbedding : Topology.IsOpenEmbedding sheetMap := by
    simpa [sheetMap, Function.comp] using!
      (hpreVOpen.isOpenEmbedding_subtypeVal.comp T.symm.isOpenEmbedding).comp hProdOpenEmbedding
  have hTy :
      T yV = (⟨q y, hyV⟩, ξ₀) := by
    ext
    · simpa using hT yV
    · rfl
  have hySheet : y ∈ Set.range sheetMap := by
    refine ⟨⟨q y, hyV⟩, ?_⟩
    have hSymm : T.symm (⟨q y, hyV⟩, ξ₀) = yV := by
      apply T.injective
      rw [T.apply_symm_apply, hTy]
    exact congrArg Subtype.val hSymm
  let hSheetHomeomorph : V ≃ₜ Set.range sheetMap :=
    (Homeomorph.Set.univ V).symm.trans <|
      (hSheetOpenEmbedding.toIsEmbedding.homeomorphImage Set.univ).trans <|
        Homeomorph.setCongr <| by
          ext z
          constructor
          · rintro ⟨w, -, rfl⟩
            exact ⟨w, rfl⟩
          · rintro ⟨w, rfl⟩
            exact ⟨w, Set.mem_univ _, rfl⟩
  have hSheetLocallyPathConnected : LocallyPathConnectedSpace (Set.range sheetMap) :=
    @Topology.IsOpenEmbedding.locallyPathConnectedSpace V (Set.range sheetMap) _ _
      hVOpen.locallyPathConnectedSpace _ hSheetHomeomorph.symm.isOpenEmbedding
  let ySheet : Set.range sheetMap := ⟨y, hySheet⟩
  have hpreOpen :
      IsOpen (Subtype.val ⁻¹' u : Set (Set.range sheetMap)) := by
    exact hu.preimage continuous_subtype_val
  have hyPre : ySheet ∈ (Subtype.val ⁻¹' u : Set (Set.range sheetMap)) := hyu
  have hPathNhds :
      pathComponentIn (Subtype.val ⁻¹' u : Set (Set.range sheetMap)) ySheet ∈
        nhds ySheet := by
    exact
      (locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mp hSheetLocallyPathConnected)
        ySheet _ hpreOpen hyPre
  rcases mem_nhds_iff.mp hPathNhds with ⟨t, htSubset, htOpen, hyt⟩
  have hImageOpen : IsOpen (Subtype.val '' t : Set Y) := by
    simpa using hSheetOpenEmbedding.isOpen_range.isOpenMap_subtype_val _ htOpen
  have hPathImageSubset :
      Subtype.val ''
          pathComponentIn (Subtype.val ⁻¹' u : Set (Set.range sheetMap)) ySheet ⊆
        pathComponentIn u y := by
    intro z hz
    rcases hz with ⟨z', hz', rfl⟩
    have hImagePath :
        IsPathConnected
          (Subtype.val ''
            pathComponentIn (Subtype.val ⁻¹' u : Set (Set.range sheetMap)) ySheet) := by
      exact (isPathConnected_pathComponentIn hyPre).image continuous_subtype_val
    have hyImage :
        y ∈
          Subtype.val ''
            pathComponentIn (Subtype.val ⁻¹' u : Set (Set.range sheetMap)) ySheet := by
      exact ⟨ySheet, mem_pathComponentIn_self hyPre, rfl⟩
    have hImageSubsetU :
        Subtype.val ''
          pathComponentIn (Subtype.val ⁻¹' u : Set (Set.range sheetMap)) ySheet ⊆ u := by
      intro w hw
      rcases hw with ⟨w', hw', rfl⟩
      simpa using pathComponentIn_subset hw'
    exact hImagePath.subset_pathComponentIn hyImage hImageSubsetU ⟨z', hz', rfl⟩
  have hImageSubset :
      (Subtype.val '' t : Set Y) ⊆ pathComponentIn u y := by
    intro z hz
    exact hPathImageSubset (Set.image_mono htSubset hz)
  exact mem_nhds_iff.mpr ⟨Subtype.val '' t, hImageSubset, hImageOpen, ⟨ySheet, hyt, rfl⟩⟩
