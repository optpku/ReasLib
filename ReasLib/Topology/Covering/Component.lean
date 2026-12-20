/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Covering.PathConnected

/-!
# Restricting a covering to a connected component

A path-connected covering over a connected base remains a path-connected covering
when restricted to a connected component of its total space. Each local sheet
over a path-connected neighborhood lies in a single component. This makes the
image of the chosen component nonempty and clopen, so the restriction is
surjective. Its local trivializations retain exactly the sheets in that
component.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 3.1.
-/

public section

variable {A : Type*} [TopologicalSpace A]

/-- The connected-component label is constant along a sheet over a path-connected neighborhood. -/
-- A local sheet is the image of a path-connected open set under a continuous section.
private theorem componentConstantOnSheet {X : Type*} [TopologicalSpace X] {q : X → A} {U : Set A}
    {I : Type*} [TopologicalSpace I] (hUPath : IsPathConnected U) (H : q ⁻¹' U ≃ₜ U × I)
    (i : I) (u₀ u : U) :
    ConnectedComponents.mk ((H.symm (u₀, i)).1) = ConnectedComponents.mk ((H.symm (u, i)).1) := by
  let sheet : U → X := fun u ↦ (H.symm (u, i)).1
  have hSheet : Continuous sheet := by
    have hpair : Continuous fun u : U ↦ (u, i) := by
      fun_prop
    exact continuous_subtype_val.comp (H.symm.continuous.comp hpair)
  have hU : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUPath.isConnected.2
  have hRange := @isPreconnected_range U X _ _ hU sheet hSheet
  exact ConnectedComponents.coe_eq_coe'.mpr
    (hRange.subset_connectedComponent ⟨u, rfl⟩ ⟨u₀, rfl⟩)

/-- Belonging to the chosen connected component is constant along a single
local sheet, so it can be checked at the basepoint of the trivialization. -/
-- This rewrites the component predicate on `U × (q ⁻¹' {a})` into one depending only on the
-- sheet index.
private theorem sheetComponent_iff_atBasepoint {X : Type*} [TopologicalSpace X] {q : X → A}
    {U : Set A} {a : A} (D : ConnectedComponents X) (haU : a ∈ U)
    (hUPath : IsPathConnected U) (H : q ⁻¹' U ≃ₜ U × (q ⁻¹' ({a} : Set A)))
    (u : U) (i : q ⁻¹' ({a} : Set A)) :
    ConnectedComponents.mk ((H.symm (u, i)).1) = D ↔
      ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D := by
  -- The component label does not change as we move in the same local sheet.
  have hsheet :
      ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) =
        ConnectedComponents.mk ((H.symm (u, i)).1) :=
    componentConstantOnSheet hUPath H i ⟨a, haU⟩ u
  simp [hsheet]

/-- Restricting a local trivialization to a connected component retains exactly the sheets
whose points over the basepoint lie in that component. -/
-- The only extra bookkeeping is that the allowed sheets are exactly the ones whose basepoint lies
-- in the chosen connected component.
private theorem componentPreimageHomeomorph {X : Type*} [TopologicalSpace X] {q : X → A}
    {U : Set A} {a : A} (D : ConnectedComponents X) (haU : a ∈ U)
    (hUPath : IsPathConnected U) (H : q ⁻¹' U ≃ₜ U × (q ⁻¹' ({a} : Set A)))
    (hH : ∀ x, (H x).1.1 = q x) :
    ∃ h :
        { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ U } ≃ₜ
          U × { i : q ⁻¹' ({a} : Set A) //
            ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D },
      ∀ x, (h x).1.1 = q x.1 := by
  let e₀ :
      { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ U } ≃ₜ
        { x : q ⁻¹' U // ConnectedComponents.mk x.1 = D } :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      left_inv := by
        intro x
        cases x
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
      { x : q ⁻¹' U // ConnectedComponents.mk x.1 = D } ≃ₜ
        { y : U × (q ⁻¹' ({a} : Set A)) //
          ConnectedComponents.mk ((H.symm y).1) = D } :=
    H.subtype fun x => by
      simp
  let e₂ :
      { y : U × (q ⁻¹' ({a} : Set A)) //
          ConnectedComponents.mk ((H.symm y).1) = D } ≃ₜ
        U × { i : q ⁻¹' ({a} : Set A) //
          ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D } :=
    { toFun := fun y ↦
        ⟨y.1.1, ⟨y.1.2,
          (sheetComponent_iff_atBasepoint (D := D) haU hUPath H y.1.1 y.1.2).mp y.2⟩⟩
      invFun := fun y ↦
        ⟨(y.1, y.2.1),
          (sheetComponent_iff_atBasepoint (D := D) haU hUPath H y.1 y.2.1).mpr y.2.2⟩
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
  -- First reassociate the nested subtype, then restrict `H`, then rewrite the predicate so it
  -- depends only on the sheet index.
  refine ⟨e₀.trans (e₁.trans e₂), ?_⟩
  intro x
  simpa [e₀, e₁, e₂] using hH ⟨x.1.1, x.2⟩

/-- The allowed sheet indices in the restricted trivialization are
homeomorphic to the actual fiber of the component projection over the basepoint. -/
-- Evaluating a chosen sheet at the basepoint gives the desired fiber point, and the inverse reads
-- off the sheet index from the ambient trivialization.
private theorem componentSheetFiberHomeomorph {X : Type*} [TopologicalSpace X] {q : X → A}
    {U : Set A} {a : A} (D : ConnectedComponents X) (haU : a ∈ U)
    (hUPath : IsPathConnected U) (H : q ⁻¹' U ≃ₜ U × (q ⁻¹' ({a} : Set A)))
    (hH : ∀ x, (H x).1.1 = q x) :
    Nonempty (
      { i : q ⁻¹' ({a} : Set A) //
          ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D } ≃ₜ
        { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ ({a} : Set A) }) := by
  let toFun :
      { i : q ⁻¹' ({a} : Set A) //
          ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D } →
        { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ ({a} : Set A) } :=
    fun i ↦
      let x : X := (H.symm (⟨a, haU⟩, i.1)).1
      have hxD : ConnectedComponents.mk x = D := i.2
      have hqa : q x ∈ ({a} : Set A) := by
        have hqa' : ((H (H.symm (⟨a, haU⟩, i.1)))).1.1 = a := by
          simp
        simpa [x] using (hH (H.symm (⟨a, haU⟩, i.1))).symm.trans hqa'
      ⟨⟨x, hxD⟩, hqa⟩
  let invFun :
      { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ ({a} : Set A) } →
        { i : q ⁻¹' ({a} : Set A) //
          ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D } :=
    fun x ↦
      let hxa : q x.1.1 = a := Set.mem_singleton_iff.mp x.2
      let hxU : q x.1.1 ∈ U := by
        simpa [hxa] using haU
      let i : q ⁻¹' ({a} : Set A) := (H ⟨x.1.1, hxU⟩).2
      have hxSheet :
          ConnectedComponents.mk ((H.symm ((H ⟨x.1.1, hxU⟩).1, i)).1) = D := by
        have hxBack : H.symm ((H ⟨x.1.1, hxU⟩).1, i) = ⟨x.1.1, hxU⟩ := by
          simp [i]
        simpa [hxBack] using x.1.2
      ⟨i,
        (sheetComponent_iff_atBasepoint (D := D) haU hUPath H (H ⟨x.1.1, hxU⟩).1 i).mp
          hxSheet⟩
  have hLeft : Function.LeftInverse invFun toFun := by
    intro i
    apply Subtype.ext
    simp [toFun, invFun]
  have hRight : Function.RightInverse invFun toFun := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    let hxa : q x.1.1 = a := Set.mem_singleton_iff.mp x.2
    let hxU : q x.1.1 ∈ U := by
      simpa [hxa] using haU
    let i : q ⁻¹' ({a} : Set A) := (H ⟨x.1.1, hxU⟩).2
    have hfst : (H ⟨x.1.1, hxU⟩).1 = ⟨a, haU⟩ := by
      apply Subtype.ext
      simpa [hxa] using hH ⟨x.1.1, hxU⟩
    have hxBack :
        H.symm (⟨a, haU⟩, i) = ⟨x.1.1, hxU⟩ := by
      rw [← hfst]
      simp [i]
    simp [toFun, invFun, i, hxBack]
  -- The two maps are continuous because they are assembled from `H` and subtype projections.
  refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := by
        have hpair : Continuous fun i :
            { i : q ⁻¹' ({a} : Set A) //
              ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D } =>
            ((⟨a, haU⟩, i.1) : U × (q ⁻¹' ({a} : Set A))) := by
          fun_prop
        have hBase :
            Continuous fun i :
                { i : q ⁻¹' ({a} : Set A) //
                  ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D } =>
              (H.symm (⟨a, haU⟩, i.1)).1 := by
          exact continuous_subtype_val.comp (H.symm.continuous.comp hpair)
        have hSub :
            Continuous fun i :
                { i : q ⁻¹' ({a} : Set A) //
                  ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D } =>
              (⟨(H.symm (⟨a, haU⟩, i.1)).1, i.2⟩ :
                { y : X // ConnectedComponents.mk y = D }) := by
          exact Continuous.subtype_mk hBase (fun i ↦ i.2)
        exact Continuous.subtype_mk hSub fun i ↦ by
          have hqa' : ((H (H.symm (⟨a, haU⟩, i.1)))).1.1 = a := by
            simp
          simpa [toFun] using (hH (H.symm (⟨a, haU⟩, i.1))).symm.trans hqa'
      continuous_invFun := by
        have hxU :
            ∀ x : { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ ({a} : Set A) },
              q x.1.1 ∈ U := by
          intro x
          have hxa : q x.1.1 = a := Set.mem_singleton_iff.mp x.2
          simpa [hxa] using haU
        have hBase :
            Continuous fun x :
                { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ ({a} : Set A) } =>
              x.1.1 := by
          exact continuous_subtype_val.comp continuous_subtype_val
        have hLift :
            Continuous fun x :
                { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ ({a} : Set A) } =>
              (⟨x.1.1, hxU x⟩ : q ⁻¹' U) := by
          exact Continuous.subtype_mk hBase hxU
        have hSecond :
            Continuous fun x :
                { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ ({a} : Set A) } =>
              (H ⟨x.1.1, hxU x⟩).2 := by
          have hComp : Continuous fun x :
              { x : { y : X // ConnectedComponents.mk y = D } // q x.1 ∈ ({a} : Set A) } =>
              H ⟨x.1.1, hxU x⟩ := H.continuous.comp hLift
          exact continuous_snd.comp hComp
        exact Continuous.subtype_mk hSecond fun x ↦ by
          let hxa : q x.1.1 = a := Set.mem_singleton_iff.mp x.2
          let hxU : q x.1.1 ∈ U := by
            simpa [hxa] using haU
          let i : q ⁻¹' ({a} : Set A) := (H ⟨x.1.1, hxU⟩).2
          have hxSheet :
              ConnectedComponents.mk ((H.symm ((H ⟨x.1.1, hxU⟩).1, i)).1) = D := by
            have hxBack : H.symm ((H ⟨x.1.1, hxU⟩).1, i) = ⟨x.1.1, hxU⟩ := by
              simp [i]
            simpa [hxBack] using x.1.2
          simpa [invFun, hxa, hxU, i] using
            (sheetComponent_iff_atBasepoint (D := D) haU hUPath H (H ⟨x.1.1, hxU⟩).1 i).mp
              hxSheet }⟩

/-- A path-connected covering map over a connected base remains a path-connected covering map
when restricted to any connected component of its total space. The component has clopen,
nonempty image, and the restricted trivializations keep exactly the sheets in that component. -/
theorem IsPathConnectedCoveringMap.restrictConnectedComponent
    {X : Type*} [TopologicalSpace X] [ConnectedSpace A]
    {q : X → A} (hq : IsPathConnectedCoveringMap q) (D : ConnectedComponents X) :
    IsPathConnectedCoveringMap (fun x : { y : X // ConnectedComponents.mk y = D } ↦ q x.1) := by
  let s : Set A := Set.range (fun x : { y : X // ConnectedComponents.mk y = D } ↦ q x.1)
  have hsClopen : IsClopen s := by
    have hsComplOpen : IsOpen sᶜ := by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      rcases hq.2 a with ⟨_hdisc, U, haU, hU, hUPath, _hqU, H, hH⟩
      refine mem_nhds_iff.mpr ⟨U, ?_, hU, haU⟩
      intro b hbU hbRange
      rcases hbRange with ⟨x, rfl⟩
      have hxU : x.1 ∈ q ⁻¹' U := hbU
      let i := (H ⟨x.1, hxU⟩).2
      have hsheet :
          ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) =
            ConnectedComponents.mk ((H.symm ((H ⟨x.1, hxU⟩).1, i)).1) :=
        componentConstantOnSheet hUPath H i ⟨a, haU⟩ (H ⟨x.1, hxU⟩).1
      have hxD :
          ConnectedComponents.mk ((H.symm ((H ⟨x.1, hxU⟩).1, i)).1) = D := by
        have hxBack : H.symm ((H ⟨x.1, hxU⟩).1, i) = ⟨x.1, hxU⟩ := by
          simp [i]
        simpa [hxBack] using x.2
      have haRange : a ∈ s := by
        refine ⟨⟨(H.symm (⟨a, haU⟩, i)).1, ?_⟩, ?_⟩
        · exact hsheet.trans hxD
        · have hqa : q ((H.symm (⟨a, haU⟩, i)).1) = a := by
            have hqa' : ((H (H.symm (⟨a, haU⟩, i)))).1.1 = a := by
              simp
            exact (hH (H.symm (⟨a, haU⟩, i))).symm.trans hqa'
          exact hqa
      exact ha haRange
    have hsOpen : IsOpen s := by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      rcases ha with ⟨x, rfl⟩
      rcases hq.2 (q x.1) with ⟨_hdisc, U, haU, hU, hUPath, _hqU, H, hH⟩
      refine mem_nhds_iff.mpr ⟨U, ?_, hU, haU⟩
      intro b hbU
      let i := (H ⟨x.1, haU⟩).2
      have hsheet :
          ConnectedComponents.mk ((H.symm (⟨b, hbU⟩, i)).1) =
            ConnectedComponents.mk ((H.symm ((H ⟨x.1, haU⟩).1,
              i)).1) :=
        componentConstantOnSheet hUPath H i ⟨b, hbU⟩
          (H ⟨x.1, haU⟩).1
      have hxD :
          ConnectedComponents.mk
              ((H.symm ((H ⟨x.1, haU⟩).1, i)).1) = D := by
        have hxBack :
            H.symm ((H ⟨x.1, haU⟩).1, i) =
              ⟨x.1, haU⟩ := by
          simp [i]
        simpa [hxBack] using x.2
      refine ⟨⟨(H.symm (⟨b, hbU⟩, i)).1, hsheet.trans hxD⟩, ?_⟩
      have hqb : q ((H.symm (⟨b, hbU⟩, i)).1) = b := by
        have hqb' : ((H (H.symm (⟨b, hbU⟩, i)))).1.1 = b := by
          simp
        exact (hH (H.symm (⟨b, hbU⟩, i))).symm.trans hqb'
      exact hqb
    exact ⟨isOpen_compl_iff.mp hsComplOpen, hsOpen⟩
  have hsNonempty : s.Nonempty := by
    rcases ConnectedComponents.surjective_coe D with ⟨x, hxD⟩
    refine ⟨q x, ?_⟩
    exact ⟨⟨x, hxD⟩, rfl⟩
  have hsUniv : s = Set.univ := hsClopen.eq_univ hsNonempty
  have hsurj : Function.Surjective (fun x : { y : X // ConnectedComponents.mk y = D } ↦ q x.1) := by
    intro a
    have ha : a ∈ s := by simp [hsUniv]
    simpa [s] using ha
  refine ⟨hsurj, fun a ↦ ?_⟩
  rcases hq.2 a with ⟨hdisc, U, haU, hU, hUPath, _hqU, H, hH⟩
  rcases componentPreimageHomeomorph D haU hUPath H hH with ⟨Hcomp, hHcomp⟩
  rcases componentSheetFiberHomeomorph D haU hUPath H hH with ⟨hFiber⟩
  have hT : DiscreteTopology
      { i : q ⁻¹' ({a} : Set A) //
        ConnectedComponents.mk ((H.symm (⟨a, haU⟩, i)).1) = D } := inferInstance
  -- Transport the model from the retained sheets to the actual fiber over `a`.
  refine ⟨hFiber.discreteTopology_iff.mp hT, U, haU, hU, hUPath, ?_,
    Hcomp.trans ((Homeomorph.refl U).prodCongr hFiber), ?_⟩
  · exact hU.preimage (hq.isCoveringMap.continuous.comp continuous_subtype_val)
  · intro x
    exact hHcomp x
