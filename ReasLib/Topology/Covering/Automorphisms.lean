/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.Groupoid.Covering.Morphisms
public import ReasLib.Topology.Covering.UniversalMorphism
public import ReasLib.Algebra.Group.Action.WeylGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Automorphisms of covering spaces

For a path-connected covering, restriction to a fiber identifies the deck group
with the automorphism group of that fiber equipped with its monodromy action.
If `H` is the image of the total space's fundamental group in the base
fundamental group, the resulting deck group is isomorphic to the Weyl group
`N(H) / H`.

For a regular covering, `H` is normal, so this is the quotient of the base
fundamental group by `H`. For a universal covering, `H` is trivial and the
deck group identifies with the base fundamental group itself.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Sections 3.5 and 3.7.
-/

@[expose] public section

open CategoryTheory
open scoped FundamentalGroup QuotientGroup

universe u

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

namespace IsPathConnectedCoveringMap

/-- The fiber map induced by a covering-space automorphism is bijective. -/
-- Proof sketch: the inverse automorphism of the covering induces the inverse map on the fiber
-- over `p e`, and the two composites are identities because `α.asIso.hom ≫ α.asIso.inv = 𝟙 _` and
-- `α.asIso.inv ≫ α.asIso.hom = 𝟙 _`.
theorem coveringSpaceAutFiberMap_bijective
    (e : E) (α : Aut (Over.mk (TopCat.ofHom p))) :
    Function.Bijective (coveringSpaceHomToFiberFun (p e) α.asIso.hom) := by
  let f := coveringSpaceHomToFiberFun (p := p) (p' := p) (p e) α.asIso.hom
  let g := coveringSpaceHomToFiberFun (p := p) (p' := p) (p e) α.asIso.inv
  have hleft : Function.LeftInverse g f := by
    intro x
    have hcomp : g ∘ f = id := by
      -- Restricting `α.asIso.hom ≫ α.asIso.inv = 𝟙` to the fiber gives a left inverse.
      calc
        g ∘ f =
            coveringSpaceHomToFiberFun (p := p) (p' := p) (p e) (α.asIso.hom ≫ α.asIso.inv) := by
              symm
              exact coveringSpaceHomToFiberFun_comp (p := p) (p e) α.asIso.hom α.asIso.inv
        _ = id := by
              simpa [coveringSpaceHomToFiberFun_id (p := p)] using
                congrArg
                  (coveringSpaceHomToFiberFun (p := p) (p' := p) (p e))
                  α.asIso.hom_inv_id
    simpa [f, g] using congrFun hcomp x
  have hright : Function.RightInverse g f := by
    intro x
    have hcomp : f ∘ g = id := by
      -- Restricting `α.asIso.inv ≫ α.asIso.hom = 𝟙` to the fiber gives a right inverse.
      calc
        f ∘ g =
            coveringSpaceHomToFiberFun (p := p) (p' := p) (p e) (α.asIso.inv ≫ α.asIso.hom) := by
              symm
              exact coveringSpaceHomToFiberFun_comp (p := p) (p e) α.asIso.inv α.asIso.hom
        _ = id := by
              simpa [coveringSpaceHomToFiberFun_id (p := p)] using
                congrArg
                  (coveringSpaceHomToFiberFun (p := p) (p' := p) (p e))
                  α.asIso.inv_hom_id
    simpa [f, g] using congrFun hcomp x
  exact ⟨hleft.injective, hright.surjective⟩

/-- The permutation of the fiber over `p e` induced by a covering-space automorphism. -/
noncomputable def coveringSpaceAutFiberPerm
    (e : E) (α : Aut (Over.mk (TopCat.ofHom p))) :
    Equiv.Perm (p ⁻¹' {p e}) :=
  Equiv.ofBijective
    (coveringSpaceHomToFiberFun (p e) α.asIso.hom)
    (coveringSpaceAutFiberMap_bijective e α)

/-- The identity covering-space automorphism induces the identity permutation on the fiber. -/
-- Proof sketch: unfold `coveringSpaceAutFiberPerm`; the identity morphism of
-- `Over.mk (TopCat.ofHom p)` restricts to the identity map on each fiber.
theorem coveringSpaceAutFiberPerm_one (e : E) :
    coveringSpaceAutFiberPerm e (1 : Aut (Over.mk (TopCat.ofHom p))) = 1 := by
  refine Equiv.Perm.ext fun x ↦ ?_
  exact congrFun (coveringSpaceHomToFiberFun_id (p := p) (p e)) x

/-- The permutation induced on the fiber is multiplicative in the covering-space automorphism. -/
-- Proof sketch: restriction to the fiber respects composition of morphisms in the over-category,
-- so the permutation attached to `α * β` is the composite of the permutations attached to `α` and
-- `β`.
theorem coveringSpaceAutFiberPerm_mul
    (e : E) (α β : Aut (Over.mk (TopCat.ofHom p))) :
    coveringSpaceAutFiberPerm e (α * β) =
      coveringSpaceAutFiberPerm e α * coveringSpaceAutFiberPerm e β := by
  refine Equiv.Perm.ext fun x ↦ ?_
  exact congrFun (coveringSpaceHomToFiberFun_comp (p := p) (p e) β.asIso.hom α.asIso.hom) x

variable [PathConnectedSpace E] [LocallyPathConnectedSpace E]

/-- The permutation induced by a covering-space automorphism is equivariant for the
monodromy action of `π₁(B, p e)` on the fiber. -/
theorem coveringSpaceAutFiberPerm_mem_gSetAut
    (hp : IsPathConnectedCoveringMap p) (e : E) (α : Aut (Over.mk (TopCat.ofHom p))) :
    coveringSpaceAutFiberPerm e α ∈
      @gSetAut (FundamentalGroup B (p e)) (p ⁻¹' {p e}) _
        (fiberMonodromyMulAction hp (p e)) :=
  (@mem_gSetAut_iff _ _ _ (fiberMonodromyMulAction hp (p e)) (coveringSpaceAutFiberPerm e α)).2
    (coveringSpaceHomToFiberFun_comm hp hp (p e) α.asIso.hom)

/-- The canonical homomorphism from covering-space automorphisms to automorphisms of the fiber as
a `π₁(B, p e)`-set. -/
noncomputable def coveringSpaceAutToFiberAutHom
    (hp : IsPathConnectedCoveringMap p) (e : E) :
    Aut (Over.mk (TopCat.ofHom p)) →*
      Aut (@Action.ofMulAction (FundamentalGroup B (p e)) (p ⁻¹' {p e}) _
        (fiberMonodromyMulAction hp (p e))) :=
  ((@autMulEquivGSetAut (FundamentalGroup B (p e)) (p ⁻¹' {p e}) _
      (fiberMonodromyMulAction hp (p e))).symm.toMonoidHom).comp
    { toFun := fun α ↦
        ⟨coveringSpaceAutFiberPerm e α, coveringSpaceAutFiberPerm_mem_gSetAut hp e α⟩
      map_one' := Subtype.ext (coveringSpaceAutFiberPerm_one e)
      map_mul' := fun α β ↦ Subtype.ext (coveringSpaceAutFiberPerm_mul e α β) }

/-- The canonical restriction homomorphism to fiber monodromy automorphisms is bijective
for a path-connected covering with path-connected, locally path-connected total space.
Both equivariant directions of a fiber automorphism lift to covering morphisms. -/
theorem coveringSpaceAutToFiberAutHom_bijective
    (hp : IsPathConnectedCoveringMap p) (e : E) :
    Function.Bijective (coveringSpaceAutToFiberAutHom hp e) := by
  have restriction_apply (α : Aut (Over.mk (TopCat.ofHom p))) (x : p ⁻¹' {p e}) :
      (coveringSpaceAutToFiberAutHom hp e α).asIso.hom.hom x =
        coveringSpaceHomToFiberFun (p e) α.asIso.hom x := rfl
  have restrict_apply (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p))
      (x : p ⁻¹' {p e}) :
      coveringSpaceHomToFiber hp hp (p e) h x = coveringSpaceHomToFiberFun (p e) h x := rfl
  constructor
  · intro α β hαβ
    apply Aut.ext
    apply Iso.ext
    apply (coveringSpaceHomToFiber_bijective hp hp (p e)).injective
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [restrict_apply, restrict_apply,
      ← restriction_apply α x, ← restriction_apply β x, hαβ]
  · intro φ
    -- Lift both equivariant directions and reflect the two inverse laws by injectivity.
    let action := fiberMonodromyMulAction hp (p e)
    let φhom : @MulActionHom (FundamentalGroup B (p e)) (FundamentalGroup B (p e)) id
        (p ⁻¹' {p e}) action.toSMul (p ⁻¹' {p e}) action.toSMul :=
      { toFun := φ.asIso.hom.hom
        map_smul' := fun γ x ↦ congrArg
          (fun k : ↥(p ⁻¹' {p e}) ⟶ ↥(p ⁻¹' {p e}) ↦ k x) (φ.asIso.hom.comm γ) }
    let φinv : @MulActionHom (FundamentalGroup B (p e)) (FundamentalGroup B (p e)) id
        (p ⁻¹' {p e}) action.toSMul (p ⁻¹' {p e}) action.toSMul :=
      { toFun := φ.asIso.inv.hom
        map_smul' := fun γ x ↦ congrArg
          (fun k : ↥(p ⁻¹' {p e}) ⟶ ↥(p ⁻¹' {p e}) ↦ k x) (φ.asIso.inv.comm γ) }
    obtain ⟨h, hh⟩ := (coveringSpaceHomToFiber_bijective hp hp (p e)).surjective φhom
    obtain ⟨i, hi⟩ := (coveringSpaceHomToFiber_bijective hp hp (p e)).surjective φinv
    have hh_apply (x : p ⁻¹' {p e}) :
        coveringSpaceHomToFiberFun (p e) h x = φ.asIso.hom.hom x :=
      (restrict_apply h x).symm.trans (DFunLike.congr_fun hh x)
    have hi_apply (x : p ⁻¹' {p e}) :
        coveringSpaceHomToFiberFun (p e) i x = φ.asIso.inv.hom x :=
      (restrict_apply i x).symm.trans (DFunLike.congr_fun hi x)
    have hhi : h ≫ i = 𝟙 (Over.mk (TopCat.ofHom p)) := by
      apply (coveringSpaceHomToFiber_bijective hp hp (p e)).injective
      refine DFunLike.ext _ _ fun x ↦ ?_
      rw [restrict_apply, restrict_apply,
        coveringSpaceHomToFiberFun_comp, coveringSpaceHomToFiberFun_id, Function.comp_apply]
      refine Eq.trans (congrArg (coveringSpaceHomToFiberFun (p e) i) (hh_apply x)) ?_
      refine Eq.trans (hi_apply (φ.asIso.hom.hom x)) ?_
      exact congrArg (fun k : ↥(p ⁻¹' {p e}) ⟶ ↥(p ⁻¹' {p e}) ↦ k x)
        (Action.hom_inv_hom φ.asIso)
    have hih : i ≫ h = 𝟙 (Over.mk (TopCat.ofHom p)) := by
      apply (coveringSpaceHomToFiber_bijective hp hp (p e)).injective
      refine DFunLike.ext _ _ fun x ↦ ?_
      rw [restrict_apply, restrict_apply,
        coveringSpaceHomToFiberFun_comp, coveringSpaceHomToFiberFun_id, Function.comp_apply]
      refine Eq.trans (congrArg (coveringSpaceHomToFiberFun (p e) h) (hi_apply x)) ?_
      refine Eq.trans (hh_apply (φ.asIso.inv.hom x)) ?_
      exact congrArg (fun k : ↥(p ⁻¹' {p e}) ⟶ ↥(p ⁻¹' {p e}) ↦ k x)
        (Action.inv_hom_hom φ.asIso)
    let α : Aut (Over.mk (TopCat.ofHom p)) := Aut.of ⟨h, i, hhi, hih⟩
    refine ⟨α, ?_⟩
    apply Aut.ext
    apply Iso.ext
    apply Action.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact (restriction_apply α x).trans (hh_apply x)

/-- The automorphism group of a covering space is canonically isomorphic to the automorphism group
of its fiber over `p e` as a `π₁(B, p e)`-set. -/
noncomputable def coveringSpaceAutMulEquivFiberAut
    (hp : IsPathConnectedCoveringMap p) (e : E) :
    Aut (Over.mk (TopCat.ofHom p)) ≃*
      Aut (@Action.ofMulAction (FundamentalGroup B (p e)) (p ⁻¹' {p e}) _
        (fiberMonodromyMulAction hp (p e))) :=
  MulEquiv.ofBijective
    (coveringSpaceAutToFiberAutHom hp e)
    (coveringSpaceAutToFiberAutHom_bijective hp e)

/-- The automorphism group of the fiber monodromy `π₁(B, p e)`-set is canonically identified with
the Weyl group of the image subgroup `(FundamentalGroup.map p e).range`. -/
noncomputable def fiberAutMulEquivWeylGroup_fundamentalGroupRange
    (hp : IsPathConnectedCoveringMap p) (e : E) :
    Aut (@Action.ofMulAction (FundamentalGroup B (p e)) (p ⁻¹' {p e}) _
        (fiberMonodromyMulAction hp (p e))) ≃*
      Subgroup.weylGroup ((FundamentalGroup.map p e).range) :=
  let x₀ : p ⁻¹' {p e} := ⟨e, rfl⟩
  let eW := @weylGroup_stabilizer_mulEquiv_aut (FundamentalGroup B (p e)) (p ⁻¹' {p e}) _
    (fiberMonodromyMulAction hp (p e)) (fiberMonodromyMulAction_isPretransitive hp e) x₀
  eW.symm.trans
    (MulEquiv.cast (fiberMonodromyMulAction_stabilizer_eq_fundamentalGroupRange hp e))

/-- For a path-connected covering with path-connected, locally path-connected total space,
its deck group is canonically isomorphic to the Weyl group of the image of `π₁(E, e)`
in `π₁(B, p e)`. -/
noncomputable def coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange
    (hp : IsPathConnectedCoveringMap p) (e : E) :
    Aut (Over.mk (TopCat.ofHom p)) ≃* Subgroup.weylGroup ((FundamentalGroup.map p e).range) :=
  (coveringSpaceAutMulEquivFiberAut hp e).trans
    (fiberAutMulEquivWeylGroup_fundamentalGroupRange hp e)

/-- The deck group equivalence to the Weyl group evaluates by restriction to the monodromy
fiber followed by the fiber automorphism group's equivalence with the Weyl group. -/
theorem coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange_apply
    (hp : IsPathConnectedCoveringMap p) (e : E) (α : Aut (Over.mk (TopCat.ofHom p))) :
    coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange hp e α =
      fiberAutMulEquivWeylGroup_fundamentalGroupRange hp e
        (coveringSpaceAutMulEquivFiberAut hp e α) := rfl

end IsPathConnectedCoveringMap

namespace IsRegularCoveringMap

variable {e : E} [PathConnectedSpace E] [LocallyPathConnectedSpace E]

/-- The deck group of a covering with path-connected, locally path-connected total space
that is regular at `e` is canonically isomorphic to `π₁(B, p e) / p_*(π₁(E, e))`. -/
noncomputable def coveringSpaceAutMulEquivQuotientFundamentalGroupRange
    (hp : IsRegularCoveringMap p e) :
    @MulEquiv (Aut (Over.mk (TopCat.ofHom p)))
      (FundamentalGroup B (p e) ⧸ (FundamentalGroup.map p e).range)
      inferInstance (@QuotientGroup.Quotient.group _ _ _ hp.normal_fundamentalGroup_map_range).toMul :=
  @MulEquiv.trans _ _ _ _ _
    (@QuotientGroup.Quotient.group _ _ _ hp.normal_fundamentalGroup_map_range).toMul
    (IsPathConnectedCoveringMap.coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange
      hp.isPathConnectedCoveringMap e)
    (@Subgroup.weylGroupMulEquivQuotientOfNormal _ _ _ hp.normal_fundamentalGroup_map_range)

/-- For a regular covering, the deck group equivalence to the quotient evaluates through
the Weyl group and its canonical equivalence with the quotient by the normal image. -/
theorem coveringSpaceAutMulEquivQuotientFundamentalGroupRange_apply
    (hp : IsRegularCoveringMap p e) (α : Aut (Over.mk (TopCat.ofHom p))) :
    coveringSpaceAutMulEquivQuotientFundamentalGroupRange hp α =
      @Subgroup.weylGroupMulEquivQuotientOfNormal _ _ _ hp.normal_fundamentalGroup_map_range
        (IsPathConnectedCoveringMap.coveringSpaceAutMulEquivWeylGroup_fundamentalGroupRange
          hp.isPathConnectedCoveringMap e α) := rfl

end IsRegularCoveringMap

namespace IsUniversalCoveringMap

variable [LocallyPathConnectedSpace E]

/-- The deck group of a universal covering with locally path-connected total space is
canonically isomorphic to `π₁(B, p e)` at every chosen basepoint. -/
noncomputable def coveringSpaceAutMulEquivFundamentalGroup
    (hp : IsUniversalCoveringMap p) (e : E) :
    Aut (Over.mk (TopCat.ofHom p)) ≃* FundamentalGroup B (p e) :=
  let pathConnected := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  let regular := hp.isRegularCoveringMap e
  let normal := regular.normal_fundamentalGroup_map_range
  let quotientMul := (@QuotientGroup.Quotient.group _ _ _ normal).toMul
  @MulEquiv.trans _ _ _ _ quotientMul _ (@IsRegularCoveringMap.coveringSpaceAutMulEquivQuotientFundamentalGroupRange _ _ _ _ p e pathConnected inferInstance regular)
    (@MulEquiv.trans _ _ _ quotientMul _ _
      (@QuotientGroup.quotientMulEquivOfEq _ _ _ _ normal inferInstance
        (hp.fundamentalGroup_map_range_eq_bot e))
      QuotientGroup.quotientBot)

/-- The universal-cover deck group equivalence evaluates through the regular-covering
quotient and the canonical quotient identifications along `p_*(π₁(E, e)) = ⊥`. -/
theorem coveringSpaceAutMulEquivFundamentalGroup_apply
    (hp : IsUniversalCoveringMap p) (e : E) (α : Aut (Over.mk (TopCat.ofHom p))) :
    let pathConnected := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
    let regular := hp.isRegularCoveringMap e
    let normal := regular.normal_fundamentalGroup_map_range
    coveringSpaceAutMulEquivFundamentalGroup hp e α =
      QuotientGroup.quotientBot
        (@QuotientGroup.quotientMulEquivOfEq _ _ _ _ normal inferInstance
          (hp.fundamentalGroup_map_range_eq_bot e)
          (@IsRegularCoveringMap.coveringSpaceAutMulEquivQuotientFundamentalGroupRange
            _ _ _ _ p e pathConnected inferInstance regular α)) := rfl

end IsUniversalCoveringMap
