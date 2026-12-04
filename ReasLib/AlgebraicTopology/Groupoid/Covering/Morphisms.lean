module

public import ReasLib.AlgebraicTopology.Groupoid.Covering
public import ReasLib.Topology.Covering.Morphism
public import ReasLib.CategoryTheory.Groupoid.Covering.Morphisms
import ReasLib.AlgebraicTopology.FundamentalGroupoid
public import ReasLib.CategoryTheory.Functor.VertexGroup

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

/-!
# Morphisms of covering spaces and their fibers

A map of covering spaces over a common base induces a morphism of the
associated fundamental groupoid coverings over the base groupoid. For
path-connected covering maps with a path-connected and locally path-connected
source total space, this construction gives a bijection on morphisms. The
lifting criterion on the groupoid side yields the corresponding inclusion of
images of fundamental groups on the topological side.

When both total spaces are path connected and locally path connected,
restriction to a fiber gives a second bijection. Maps of coverings correspond
to maps of the fibers that commute with the monodromy action of the
fundamental group of the base at the chosen point.

## References

* J. Peter May, *A Concise Course in Algebraic Topology* (1999), Section 3.7.
-/

public section

open CategoryTheory FundamentalGroupoid
open CategoryTheory.Functor.IsCovering
open scoped FundamentalGroup

universe u

namespace IsPathConnectedCoveringMap

variable {E E' B : Type u}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  {p : C(E, B)} {p' : C(E', B)}

/-- The induced morphism on fundamental groupoids of a morphism of covering spaces over `B`. -/
@[expose] noncomputable def fundamentalGroupoidMapHom
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) :
    Cat.of (FundamentalGroupoid E) ⟶ Cat.of (FundamentalGroupoid E') :=
  (FundamentalGroupoid.map h.left.hom).toCatHom

/-- A path-connected covering space over `B`, viewed as the induced functor over `Π(B)`. -/
@[expose] noncomputable def toFundamentalGroupoidCovering (hp : IsPathConnectedCoveringMap p) :
    Over (Cat.of (FundamentalGroupoid B)) :=
  Over.mk hp.fundamentalGroupoidMap.toCatHom

/-- The induced morphism on fundamental groupoids from a morphism of covering spaces over `B`
commutes with the covering projections to `Π(B)`. -/
-- Proof sketch: apply `TopCat.Hom.hom` to the commutative triangle `Over.w h`, then use the
-- functoriality of `FundamentalGroupoid.map` and finally pass to `Cat` via `Functor.toCatHom`.
theorem fundamentalGroupoidMapHom_comm
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p')
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) :
    fundamentalGroupoidMapHom h ≫ hp'.fundamentalGroupoidMap.toCatHom =
      hp.fundamentalGroupoidMap.toCatHom := by
  -- First rewrite the over-category commutative triangle as an equality of continuous maps.
  have hcomm : p'.comp h.left.hom = p :=
    congrArg (fun f : TopCat.of E ⟶ TopCat.of B ↦ f.hom) (Over.w h)
  have hcomp :
      fundamentalGroupoidMapHom h ≫ hp'.fundamentalGroupoidMap.toCatHom =
        (FundamentalGroupoid.map (p'.comp h.left.hom)).toCatHom := by
    -- Functoriality of `FundamentalGroupoid.map` turns composition of maps into composition of functors.
    exact congrArg Functor.toCatHom (FundamentalGroupoid.map_comp p' h.left.hom).symm
  have hmap :
      (FundamentalGroupoid.map (p'.comp h.left.hom)).toCatHom =
        hp.fundamentalGroupoidMap.toCatHom := by
    -- Replacing `p' ∘ h` by `p` finishes the comparison on the base groupoid.
    exact congrArg Functor.toCatHom (congrArg FundamentalGroupoid.map hcomm)
  exact hcomp.trans hmap

/-- A morphism of covering spaces over `B` induces a morphism of the associated coverings over
`Π(B)`. -/
@[expose] noncomputable def toFundamentalGroupoidCoveringHom
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p')
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) :
    hp.toFundamentalGroupoidCovering ⟶ hp'.toFundamentalGroupoidCovering :=
  Over.homMk (fundamentalGroupoidMapHom h) (fundamentalGroupoidMapHom_comm hp hp' h)

/-- Membership in the topological image subgroup at the chosen source
basepoint implies membership in the corresponding transported categorical subgroup. -/
private theorem mem_groupoidRange_of_mem_fundamentalGroupRange
    (hp : IsPathConnectedCoveringMap p) (e₀ : E)
    (γ : FundamentalGroup B (p e₀))
    (hγ : γ ∈ (FundamentalGroup.mapOfEq p rfl).range) :
    let ξ : hp.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e₀)) :=
      ⟨FundamentalGroupoid.mk e₀, rfl⟩
    γ ∈ ξ.2 ▸ (hp.fundamentalGroupoidMap.mapVertexGroup ξ.1).range := by
  -- Rewrite transported membership to the literal basepoint and use the same loop witness.
  dsimp
  have hγ' :
      eqToHom rfl ≫ γ ≫ eqToHom rfl.symm ∈
        (hp.fundamentalGroupoidMap.mapVertexGroup (FundamentalGroupoid.mk e₀)).range := by
    rcases MonoidHom.mem_range.mp hγ with ⟨δ, rfl⟩
    exact MonoidHom.mem_range.mpr ⟨δ, by
      change ((FundamentalGroupoid.map p).mapVertexGroup (FundamentalGroupoid.mk e₀)) δ =
        eqToHom rfl ≫ (FundamentalGroup.mapOfEq p rfl) δ ≫ eqToHom rfl.symm
      rw [← FundamentalGroup.mapOfEq_rfl (f := p) (x := e₀)]
      simp⟩
  exact
    (Functor.mem_transport_mapVertexGroup_range_iff
      (p := hp.fundamentalGroupoidMap) (e := FundamentalGroupoid.mk e₀) rfl γ).2 hγ'

/-- Membership in the transported categorical subgroup at a target
fiber point implies membership in the topological image subgroup at the corresponding lifted point.
-/
private theorem mem_fundamentalGroupRange_of_mem_groupoidRange
    (hp' : IsPathConnectedCoveringMap p') (e₀ : E)
    (ξ' : hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e₀)))
    (γ : FundamentalGroup B (p e₀))
    (hγ : γ ∈ ξ'.2 ▸ (hp'.fundamentalGroupoidMap.mapVertexGroup ξ'.1).range) :
    γ ∈ (FundamentalGroup.mapOfEq p'
      (hp'.fundamentalGroupoidMapFiberEquiv (p e₀) ξ').2).range := by
  -- Unpack the categorical fiber point and conjugate the witness through the transport equality.
  rcases ξ' with ⟨⟨x⟩, hx⟩
  have hx' : p' x = p e₀ := by
    simpa [IsPathConnectedCoveringMap.fundamentalGroupoidMap] using congrArg FundamentalGroupoid.as hx
  have hγ' :
      eqToHom hx ≫ γ ≫ eqToHom hx.symm ∈
        (hp'.fundamentalGroupoidMap.mapVertexGroup (FundamentalGroupoid.mk x)).range := by
    exact
      (Functor.mem_transport_mapVertexGroup_range_iff
        (p := hp'.fundamentalGroupoidMap) (e := FundamentalGroupoid.mk x) hx γ).1 hγ
  rcases MonoidHom.mem_range.mp hγ' with ⟨δ, hδ⟩
  refine MonoidHom.mem_range.mpr ⟨δ, ?_⟩
  change eqToHom hx.symm ≫
      (hp'.fundamentalGroupoidMap.mapVertexGroup (FundamentalGroupoid.mk x)) δ ≫
      eqToHom hx = γ
  calc
    _ = eqToHom hx.symm ≫ (eqToHom hx ≫ γ ≫ eqToHom hx.symm) ≫ eqToHom hx :=
      congrArg (fun η ↦ eqToHom hx.symm ≫ η ≫ eqToHom hx) hδ
    _ = γ := by
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]

/-- A morphism over the base fundamental groupoid gives an inclusion of the images of the ordinary
fundamental groups at a source point and its corresponding target fiber point. -/
theorem subgroup_condition_topological_of_groupoid
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p') (e₀ : E)
    (k : Over.mk hp.fundamentalGroupoidMap.toCatHom ⟶ Over.mk hp'.fundamentalGroupoidMap.toCatHom)
    (ξ' : hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e₀)))
    (hξ : ξ'.1 = k.left.toFunctor.obj (FundamentalGroupoid.mk e₀)) :
    (FundamentalGroup.mapOfEq p rfl).range ≤
      (FundamentalGroup.mapOfEq p' (hp'.fundamentalGroupoidMapFiberEquiv (p e₀) ξ').2).range := by
  let ξ : hp.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e₀)) :=
    ⟨FundamentalGroupoid.mk e₀, rfl⟩
  have hk :
      k.left.toFunctor ⋙ hp'.fundamentalGroupoidMap = hp.fundamentalGroupoidMap := by
    -- The over-category relation says the induced functors commute with the projection to `Π(B)`.
    exact congrArg (fun F ↦ F.toFunctor) (Over.w k)
  have hsub_groupoid :
      ξ.2 ▸ (hp.fundamentalGroupoidMap.mapVertexGroup ξ.1).range ≤
        ξ'.2 ▸ (hp'.fundamentalGroupoidMap.mapVertexGroup ξ'.1).range := by
    -- Apply the covering-groupoid lifting criterion at the chosen source point `ξ`.
    exact Functor.mapVertexGroup_range_le_of_lift
      (p := hp'.fundamentalGroupoidMap) (f := hp.fundamentalGroupoidMap)
      (g := k.left.toFunctor) ξ.1 ξ' hk hξ.symm
  intro γ hγ
  have hγ_source :
      γ ∈ ξ.2 ▸ (hp.fundamentalGroupoidMap.mapVertexGroup ξ.1).range :=
    mem_groupoidRange_of_mem_fundamentalGroupRange hp e₀ γ hγ
  have hγ_target :
      γ ∈ ξ'.2 ▸ (hp'.fundamentalGroupoidMap.mapVertexGroup ξ'.1).range :=
    hsub_groupoid hγ_source
  -- Convert the transported categorical target membership back into the topological subgroup.
  exact mem_fundamentalGroupRange_of_mem_groupoidRange hp' e₀ ξ' γ hγ_target

section

variable [PathConnectedSpace E] [LocallyPathConnectedSpace E]

/-- For path-connected covering maps over `B` with path-connected and locally path-connected
source total space, the fundamental groupoid functor induces a bijection between morphisms of
covering spaces over `B` and morphisms of the induced covering functors over `Π(B)`. -/
-- At a chosen source point, the two based morphism criteria use the same subgroup inclusion.
theorem toFundamentalGroupoidCoveringHom_bijective
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p') :
    Function.Bijective (toFundamentalGroupoidCoveringHom hp hp') := by
  constructor
  · intro h₁ h₂ hk
    apply Over.OverMorphism.ext
    ext x
    -- Equality of induced groupoid maps forces equality on every object `mk x`.
    have hobj :
        (toFundamentalGroupoidCoveringHom hp hp' h₁).left.toFunctor.obj
            (FundamentalGroupoid.mk x) =
          (toFundamentalGroupoidCoveringHom hp hp' h₂).left.toFunctor.obj
            (FundamentalGroupoid.mk x) := by
      simpa using
        congrArg
          (fun k : hp.toFundamentalGroupoidCovering ⟶ hp'.toFundamentalGroupoidCovering ↦
            k.left.toFunctor.obj (FundamentalGroupoid.mk x))
          hk
    exact congrArg FundamentalGroupoid.as hobj
  · intro k
    -- Work at one chosen point of the source cover and compare the two classification theorems there.
    obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
    let e : p ⁻¹' {p e₀} := ⟨e₀, rfl⟩
    let ξ : hp.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e₀)) :=
      ⟨FundamentalGroupoid.mk e₀, rfl⟩
    let ξ' : hp'.fundamentalGroupoidMap.Fiber (FundamentalGroupoid.mk (p e₀)) := by
      refine ⟨k.left.toFunctor.obj ξ.1, ?_⟩
      -- The over-category relation for `k` shows that the image still lies over `mk (p e₀)`.
      have hobj := congrArg
        (fun F : FundamentalGroupoid E ⥤ FundamentalGroupoid B ↦ F.obj ξ.1)
        (congrArg (fun F => F.toFunctor) (Over.w k))
      exact hobj
    let e' : p' ⁻¹' {p e₀} := hp'.fundamentalGroupoidMapFiberEquiv (p e₀) ξ'
    have hsub_groupoid :
        ξ.2 ▸ (hp.fundamentalGroupoidMap.mapVertexGroup ξ.1).range ≤
          ξ'.2 ▸ (hp'.fundamentalGroupoidMap.mapVertexGroup ξ'.1).range :=
      -- The given morphism of covering functors is already a lift, so it yields the subgroup inclusion.
      Functor.mapVertexGroup_range_le_of_lift
        (p := hp'.fundamentalGroupoidMap) (f := hp.fundamentalGroupoidMap)
        (g := k.left.toFunctor) ξ.1 ξ' (by
          exact congrArg (fun F => F.toFunctor) (Over.w k)) rfl
    rcases
        (existsUnique_coveringSpaceMorphism_iff_fundamentalGroup_range_le
          hp hp' (p e₀) e e').mpr
          (fun γ hγ ↦ mem_fundamentalGroupRange_of_mem_groupoidRange hp' e₀ ξ' γ
            (hsub_groupoid (mem_groupoidRange_of_mem_fundamentalGroupRange hp e₀ γ hγ))) with
      ⟨h, hh, _⟩
    refine ⟨h, ?_⟩
    have hξ' : FundamentalGroupoid.mk e'.1 = ξ'.1 := by
      -- Re-expanding the fiber equivalence identifies the target categorical point with `ξ'`.
      have hξ'_eq :
          (hp'.fundamentalGroupoidMapFiberEquiv (p e₀)).symm e' = ξ' := by
        exact (hp'.fundamentalGroupoidMapFiberEquiv (p e₀)).symm_apply_apply ξ'
      exact congrArg Subtype.val hξ'_eq
    have hh_groupoid :
        (toFundamentalGroupoidCoveringHom hp hp' h).left.toFunctor.obj ξ.1 = ξ'.1 := by
      -- The constructed topological map hits the prescribed fiber point, so its induced functor does too.
      have hh_to_target :
          (toFundamentalGroupoidCoveringHom hp hp' h).left.toFunctor.obj ξ.1 =
            FundamentalGroupoid.mk e'.1 := by
        change FundamentalGroupoid.mk (h.left.hom e.1) = FundamentalGroupoid.mk e'.1
        exact congrArg FundamentalGroupoid.mk hh
      exact hh_to_target.trans hξ'
    rcases
        (existsUnique_map_iff_mapVertexGroup_range_le
          (p := hp.fundamentalGroupoidMap) (p' := hp'.fundamentalGroupoidMap)
          hp'.fundamentalGroupoidMap_isCovering (FundamentalGroupoid.mk (p e₀)) ξ ξ').mpr
          hsub_groupoid with
      ⟨g, _, huniqg⟩
    have hk_eq : k = g := huniqg k rfl
    have hh_eq : toFundamentalGroupoidCoveringHom hp hp' h = g := by
      exact huniqg _ hh_groupoid
    exact hh_eq.trans hk_eq.symm

end

/-- Restriction to an ordinary fiber agrees pointwise with restriction on the induced
covering functors, transported across their canonical fiber equivalences. -/
theorem coveringSpaceHomToFiberFun_eq_transport
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace E'] [LocallyPathConnectedSpace E']
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p') (b : B)
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) (e : p ⁻¹' {b}) :
    coveringSpaceHomToFiberFun b h e =
      hp'.fundamentalGroupoidMapFiberEquiv b
        (mapOfCoveringsToFiberFun (mk b) (hp.toFundamentalGroupoidCoveringHom hp' h)
          ((hp.fundamentalGroupoidMapFiberEquiv b).symm e)) := by
  apply Subtype.ext
  rfl

/-- Restriction of an over-morphism to the fiber over `b` commutes with the monodromy
action of `π₁(B, b)`. Fiber restriction on the induced covering functors commutes with
translation along the corresponding loop arrow. -/
theorem coveringSpaceHomToFiberFun_comm
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace E'] [LocallyPathConnectedSpace E']
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p') (b : B)
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) (γ : FundamentalGroup B b)
    (e : p ⁻¹' {b}) :
    coveringSpaceHomToFiberFun b h ((fiberMonodromyMulAction hp b).smul γ e) =
      (fiberMonodromyMulAction hp' b).smul γ (coveringSpaceHomToFiberFun b h e) := by
  change coveringSpaceHomToFiberFun b h (hp.fiberTranslationMap γ.toPath e) =
    hp'.fiberTranslationMap γ.toPath (coveringSpaceHomToFiberFun b h e)
  simpa only [coveringSpaceHomToFiberFun_eq_transport hp hp' b h,
    hp.fiberTranslationMap_apply, Equiv.symm_apply_apply,
    hp'.fundamentalGroupoidMapFiberEquiv_fiberTranslation] using
    congrArg (hp'.fundamentalGroupoidMapFiberEquiv b)
      (mapOfCoveringsToFiberFun_natural hp.fundamentalGroupoidMap_isCovering
        hp'.fundamentalGroupoidMap_isCovering (hp.toFundamentalGroupoidCoveringHom hp' h)
        γ.toArrow ((hp.fundamentalGroupoidMapFiberEquiv b).symm e))

/-- Restriction to the fiber over `b` as a bundled `π₁(B, b)`-equivariant map for the
two ordinary fiber monodromy actions. -/
@[expose] def coveringSpaceHomToFiber
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace E'] [LocallyPathConnectedSpace E']
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p') (b : B)
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) :
    @MulActionHom (FundamentalGroup B b) (FundamentalGroup B b) id
      (p ⁻¹' {b}) (fiberMonodromyMulAction hp b).toSMul
      (p' ⁻¹' {b}) (fiberMonodromyMulAction hp' b).toSMul :=
  @MulActionHom.mk _ _ id _ (fiberMonodromyMulAction hp b).toSMul
    _ (fiberMonodromyMulAction hp' b).toSMul
    (coveringSpaceHomToFiberFun b h) (coveringSpaceHomToFiberFun_comm hp hp' b h)

/-- For path-connected covering maps `p` and `p'` with path-connected, locally
path-connected total spaces, restriction to the fiber over `b` bijects morphisms over
`B` with `π₁(B, b)`-equivariant maps between the ordinary fibers. The induced covering
functors give the corresponding bijection on categorical fibers. -/
theorem coveringSpaceHomToFiber_bijective
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace E'] [LocallyPathConnectedSpace E']
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p') (b : B) :
    Function.Bijective (coveringSpaceHomToFiber hp hp' b) := by
  let P := hp.fundamentalGroupoidMap_isCovering
  let P' := hp'.fundamentalGroupoidMap_isCovering
  let e₁ := hp.fundamentalGroupoidMapFiberEquiv b
  let e₂ := hp'.fundamentalGroupoidMapFiberEquiv b
  have hTop := toFundamentalGroupoidCoveringHom_bijective hp hp'
  have hGroupoid := mapOfCoveringsToFiber_bijective P P' (mk b)
  have transport (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p'))
      (ξ : hp.fundamentalGroupoidMap.Fiber (mk b)) :
      coveringSpaceHomToFiber hp hp' b h (e₁ ξ) =
        e₂ (mapOfCoveringsToFiber P P' (mk b) (hp.toFundamentalGroupoidCoveringHom hp' h) ξ) := by
    change coveringSpaceHomToFiberFun b h (e₁ ξ) =
      e₂ (mapOfCoveringsToFiberFun (mk b) (hp.toFundamentalGroupoidCoveringHom hp' h) ξ)
    simpa only [e₁, e₂, Equiv.symm_apply_apply] using
      coveringSpaceHomToFiberFun_eq_transport hp hp' b h (e₁ ξ)
  constructor
  · intro h₁ h₂ hEq
    apply hTop.injective
    apply hGroupoid.injective
    refine DFunLike.ext _ _ fun ξ ↦ e₂.injective ?_
    exact (transport h₁ ξ).symm.trans ((DFunLike.congr_fun hEq (e₁ ξ)).trans (transport h₂ ξ))
  · intro φ
    let φcat : @MulActionHom (mk b ⟶ mk b) (mk b ⟶ mk b) id
        (hp.fundamentalGroupoidMap.Fiber (mk b)) (fiberTranslationMulAction P (mk b)).toSMul
        (hp'.fundamentalGroupoidMap.Fiber (mk b)) (fiberTranslationMulAction P' (mk b)).toSMul :=
      @MulActionHom.mk _ _ id _ (fiberTranslationMulAction P (mk b)).toSMul
        _ (fiberTranslationMulAction P' (mk b)).toSMul
        (fun ξ ↦ e₂.symm (φ (e₁ ξ))) (fun γ ξ ↦ by
          let δ : FundamentalGroup B b := (γ⁻¹ : mk b ⟶ mk b)
          -- Categorical scalars translate along the inverse arrow.
          apply e₂.injective
          change e₂ (e₂.symm (φ (e₁ (Functor.IsCovering.fiberTranslationMap P δ.toArrow ξ)))) =
            e₂ (Functor.IsCovering.fiberTranslationMap P' δ.toArrow (e₂.symm (φ (e₁ ξ))))
          simp only [e₁, e₂, Equiv.apply_symm_apply,
            fundamentalGroupoidMapFiberEquiv_fiberTranslation]
          exact @MulActionHom.map_smul' _ _ id _ (fiberMonodromyMulAction hp b).toSMul
            _ (fiberMonodromyMulAction hp' b).toSMul φ δ (e₁ ξ))
    obtain ⟨k, hk⟩ := hGroupoid.surjective φcat
    obtain ⟨h, rfl⟩ := hTop.surjective k
    refine ⟨h, DFunLike.ext _ _ fun e ↦ ?_⟩
    obtain ⟨ξ, rfl⟩ := e₁.surjective e
    calc
      coveringSpaceHomToFiber hp hp' b h (e₁ ξ) =
          e₂ (mapOfCoveringsToFiber P P' (mk b)
            (hp.toFundamentalGroupoidCoveringHom hp' h) ξ) := transport h ξ
      _ = e₂ (φcat ξ) := congrArg e₂ (DFunLike.congr_fun hk ξ)
      _ = φ (e₁ ξ) := e₂.apply_symm_apply _

end IsPathConnectedCoveringMap
