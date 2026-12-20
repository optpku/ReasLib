/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Groupoid.Covering.Morphisms
public import ReasLib.Algebra.Group.Action.WeylGroup
public import ReasLib.CategoryTheory.Functor.VertexGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Automorphisms of groupoid coverings

A covering automorphism restricts to a permutation of each fiber that commutes
with the action of the base vertex group by lifting loops. For a covering
`p : E ⥤ B` with connected total groupoid, restriction to the fiber over `p.obj e`
identifies the covering automorphism group with the group of equivariant
permutations of that fiber.

The stabilizer of the point given by `e` is the image of the vertex group at `e`.
The covering automorphism group is isomorphic to the Weyl group of this image,
its normalizer modulo the image. For a regular covering the normalizer is the
whole base vertex group, and for a universal covering the automorphism group is
the base vertex group itself.
-/

@[expose] public section

universe u v

open CategoryTheory
open scoped QuotientGroup

namespace CategoryTheory.Functor

variable {E B : Type u} [Groupoid.{v} E] [Groupoid.{v} B]
variable {p : E ⥤ B}

namespace IsCovering

/-- The induced map on the fiber over `p.obj e` coming from a covering automorphism is bijective. -/
theorem autFiberMap_bijective (hp : Functor.IsCovering p) (e : E)
    (α : Aut (Over.mk p.toCatHom)) :
    Function.Bijective
      (mapOfCoveringsToFiberFun (p.obj e) α.asIso.hom) := by
  let f := mapOfCoveringsToFiberFun (p := p) (p.obj e) α.asIso.hom
  let g := mapOfCoveringsToFiberFun (p := p) (p.obj e) α.asIso.inv
  have hleft : Function.LeftInverse g f := by
    intro x
    have hcomp : g ∘ f = id := by
      -- Restricting `α.asIso.hom ≫ α.asIso.inv = 𝟙` to the fiber gives a left inverse.
      calc
        g ∘ f = mapOfCoveringsToFiberFun (p := p) (p.obj e) (α.asIso.hom ≫ α.asIso.inv) := by
          symm
          exact mapOfCoveringsToFiberFun_comp (p := p) (p.obj e) α.asIso.hom α.asIso.inv
        _ = id := by
          simpa [mapOfCoveringsToFiberFun_id (p := p)] using
            congrArg (mapOfCoveringsToFiberFun (p := p) (p.obj e)) α.asIso.hom_inv_id
    simpa [f, g] using congrFun hcomp x
  have hright : Function.RightInverse g f := by
    intro x
    have hcomp : f ∘ g = id := by
      -- Restricting `α.asIso.inv ≫ α.asIso.hom = 𝟙` to the fiber gives a right inverse.
      calc
        f ∘ g = mapOfCoveringsToFiberFun (p := p) (p.obj e) (α.asIso.inv ≫ α.asIso.hom) := by
          symm
          exact mapOfCoveringsToFiberFun_comp (p := p) (p.obj e) α.asIso.inv α.asIso.hom
        _ = id := by
          simpa [mapOfCoveringsToFiberFun_id (p := p)] using
            congrArg (mapOfCoveringsToFiberFun (p := p) (p.obj e)) α.asIso.inv_hom_id
    simpa [f, g] using congrFun hcomp x
  exact ⟨hleft.injective, hright.surjective⟩

/-- The permutation of the fiber over `p.obj e` induced by a covering automorphism. -/
noncomputable def autFiberPerm (hp : Functor.IsCovering p) (e : E)
    (α : Aut (Over.mk p.toCatHom)) : Equiv.Perm (p.Fiber (p.obj e)) :=
  Equiv.ofBijective
    (mapOfCoveringsToFiberFun (p.obj e) α.asIso.hom)
    (autFiberMap_bijective hp e α)

/-- The permutation induced on the fiber by a covering automorphism is equivariant for the
fiber-translation `π(B, p.obj e)`-action. -/
theorem autFiberPerm_mem_gSetAut (hp : Functor.IsCovering p) (e : E)
    (α : Aut (Over.mk p.toCatHom)) :
    autFiberPerm hp e α ∈
      @gSetAut (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
        (fiberTranslationMulAction hp (p.obj e)) := by
  exact (@mem_gSetAut_iff _ _ _ (fiberTranslationMulAction hp (p.obj e)) (autFiberPerm hp e α)).2
    (mapOfCoveringsToFiberFun_comm hp hp (p.obj e) α.asIso.hom)

/-- The permutation induced by the identity covering automorphism is the identity on the fiber. -/
theorem autFiberPerm_one (hp : Functor.IsCovering p) (e : E) :
    autFiberPerm hp e (1 : Aut (Over.mk p.toCatHom)) = 1 := by
  ext x
  -- The identity over-morphism restricts to the identity on the fiber.
  change mapOfCoveringsToFiberFun (p := p) (p.obj e) (𝟙 (Over.mk p.toCatHom)) x = x
  simpa [mapOfCoveringsToFiberFun_id (p := p)]

/-- The permutation induced on the fiber is multiplicative in the covering automorphism. -/
theorem autFiberPerm_mul (hp : Functor.IsCovering p) (e : E)
    (α β : Aut (Over.mk p.toCatHom)) :
    autFiberPerm hp e (α * β) =
      autFiberPerm hp e α * autFiberPerm hp e β := by
  ext x
  -- Restriction to the fiber respects composition of covering automorphisms.
  change mapOfCoveringsToFiberFun (p := p) (p.obj e) ((α * β).asIso.hom) x =
    mapOfCoveringsToFiberFun (p := p) (p.obj e) α.asIso.hom
      (mapOfCoveringsToFiberFun (p := p) (p.obj e) β.asIso.hom x)
  rw [show (α * β).asIso.hom = β.asIso.hom ≫ α.asIso.hom by rfl]
  simpa [Function.comp] using
    congrFun (mapOfCoveringsToFiberFun_comp (p := p) (p.obj e) β.asIso.hom α.asIso.hom) x

/-- The canonical homomorphism from covering automorphisms to automorphisms of the fiber as a
`π(B, p.obj e)`-set. -/
noncomputable def autToFiberAutHom (hp : Functor.IsCovering p) (e : E) :
    Aut (Over.mk p.toCatHom) →* Aut (@Action.ofMulAction (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
      (fiberTranslationMulAction hp (p.obj e))) :=
  ((@autMulEquivGSetAut (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
    (fiberTranslationMulAction hp (p.obj e))).symm.toMonoidHom).comp
    { toFun := fun α ↦ ⟨autFiberPerm hp e α, autFiberPerm_mem_gSetAut hp e α⟩
      map_one' := Subtype.ext (autFiberPerm_one hp e)
      map_mul' := fun α β ↦ Subtype.ext (autFiberPerm_mul hp e α β) }

/-- The canonical homomorphism from covering automorphisms to `G`-set automorphisms of the fiber
is bijective when the total groupoid is connected. -/
theorem autToFiberAutHom_bijective [IsConnected E]
    (hp : Functor.IsCovering p) (e : E) :
    Function.Bijective (autToFiberAutHom hp e) := by
  have restriction_apply (α : Aut (Over.mk p.toCatHom)) (x : p.Fiber (p.obj e)) :
      (autToFiberAutHom hp e α).asIso.hom.hom x =
        mapOfCoveringsToFiberFun (p.obj e) α.asIso.hom x := rfl
  constructor
  · intro α β hαβ
    apply Aut.ext
    apply Iso.ext
    apply (mapOfCoveringsToFiber_bijective hp hp (p.obj e)).injective
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [mapOfCoveringsToFiber_apply, mapOfCoveringsToFiber_apply,
      ← restriction_apply α x, ← restriction_apply β x, hαβ]
  · intro φ
    -- Lift both equivariant directions and reflect the two inverse laws by injectivity.
    let action := fiberTranslationMulAction hp (p.obj e)
    let φhom : @MulActionHom (p.obj e ⟶ p.obj e) (p.obj e ⟶ p.obj e) id
        (p.Fiber (p.obj e)) action.toSMul (p.Fiber (p.obj e)) action.toSMul :=
      { toFun := φ.asIso.hom.hom
        map_smul' := fun γ x ↦ congrArg
          (fun k : p.Fiber (p.obj e) ⟶ p.Fiber (p.obj e) ↦ k x) (φ.asIso.hom.comm γ) }
    let φinv : @MulActionHom (p.obj e ⟶ p.obj e) (p.obj e ⟶ p.obj e) id
        (p.Fiber (p.obj e)) action.toSMul (p.Fiber (p.obj e)) action.toSMul :=
      { toFun := φ.asIso.inv.hom
        map_smul' := fun γ x ↦ congrArg
          (fun k : p.Fiber (p.obj e) ⟶ p.Fiber (p.obj e) ↦ k x) (φ.asIso.inv.comm γ) }
    obtain ⟨h, hh⟩ := (mapOfCoveringsToFiber_bijective hp hp (p.obj e)).surjective φhom
    obtain ⟨i, hi⟩ := (mapOfCoveringsToFiber_bijective hp hp (p.obj e)).surjective φinv
    have hh_apply (x : p.Fiber (p.obj e)) :
        mapOfCoveringsToFiberFun (p.obj e) h x = φ.asIso.hom.hom x :=
      (mapOfCoveringsToFiber_apply hp hp (p.obj e) h x).symm.trans (DFunLike.congr_fun hh x)
    have hi_apply (x : p.Fiber (p.obj e)) :
        mapOfCoveringsToFiberFun (p.obj e) i x = φ.asIso.inv.hom x :=
      (mapOfCoveringsToFiber_apply hp hp (p.obj e) i x).symm.trans (DFunLike.congr_fun hi x)
    have hhi : h ≫ i = 𝟙 (Over.mk p.toCatHom) := by
      apply (mapOfCoveringsToFiber_bijective hp hp (p.obj e)).injective
      refine DFunLike.ext _ _ fun x ↦ ?_
      rw [mapOfCoveringsToFiber_apply, mapOfCoveringsToFiber_apply,
        mapOfCoveringsToFiberFun_comp, mapOfCoveringsToFiberFun_id, Function.comp_apply]
      refine Eq.trans (congrArg (mapOfCoveringsToFiberFun (p.obj e) i) (hh_apply x)) ?_
      refine Eq.trans (hi_apply (φ.asIso.hom.hom x)) ?_
      exact congrArg (fun k : p.Fiber (p.obj e) ⟶ p.Fiber (p.obj e) ↦ k x)
        (Action.hom_inv_hom φ.asIso)
    have hih : i ≫ h = 𝟙 (Over.mk p.toCatHom) := by
      apply (mapOfCoveringsToFiber_bijective hp hp (p.obj e)).injective
      refine DFunLike.ext _ _ fun x ↦ ?_
      rw [mapOfCoveringsToFiber_apply, mapOfCoveringsToFiber_apply,
        mapOfCoveringsToFiberFun_comp, mapOfCoveringsToFiberFun_id, Function.comp_apply]
      refine Eq.trans (congrArg (mapOfCoveringsToFiberFun (p.obj e) h) (hi_apply x)) ?_
      refine Eq.trans (hh_apply (φ.asIso.inv.hom x)) ?_
      exact congrArg (fun k : p.Fiber (p.obj e) ⟶ p.Fiber (p.obj e) ↦ k x)
        (Action.inv_hom_hom φ.asIso)
    let α : Aut (Over.mk p.toCatHom) := Aut.of ⟨h, i, hhi, hih⟩
    refine ⟨α, ?_⟩
    apply Aut.ext
    apply Iso.ext
    apply Action.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact (restriction_apply α x).trans (hh_apply x)

/-- For a connected covering functor `p : E ⥤ B`, the automorphism group
of the covering is canonically isomorphic to the automorphism group of the fiber over `p.obj e`
as a `π(B, p.obj e)`-set. -/
noncomputable def autMulEquivFiberAut [IsConnected E]
    (hp : Functor.IsCovering p) (e : E) :
    Aut (Over.mk p.toCatHom) ≃* Aut (@Action.ofMulAction (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
      (fiberTranslationMulAction hp (p.obj e))) :=
  MulEquiv.ofBijective
    (autToFiberAutHom hp e)
    (autToFiberAutHom_bijective hp e)

/-- The fiber automorphism equivalence evaluates by the canonical restriction homomorphism
`autToFiberAutHom`. -/
theorem autMulEquivFiberAut_apply [IsConnected E]
    (hp : Functor.IsCovering p) (e : E) (α : Aut (Over.mk p.toCatHom)) :
    autMulEquivFiberAut hp e α = autToFiberAutHom hp e α := rfl

/-- The fiber automorphism equivalence has underlying restriction homomorphism
`autToFiberAutHom`. -/
@[simp] theorem autMulEquivFiberAut_toMonoidHom [IsConnected E]
    (hp : Functor.IsCovering p) (e : E) :
    (autMulEquivFiberAut hp e).toMonoidHom = autToFiberAutHom hp e := rfl

/-- The automorphism group of the fiber-translation action is canonically identified with the Weyl
group of the image subgroup `p(π(E, e)) ≤ π(B, p.obj e)`. -/
noncomputable def fiberAutMulEquivWeylGroup [IsConnected E]
    (hp : Functor.IsCovering p) (e : E) :
    Aut (@Action.ofMulAction (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
      (fiberTranslationMulAction hp (p.obj e))) ≃*
      Subgroup.weylGroup ((Functor.mapVertexGroup p e).range) :=
  let x₀ : p.Fiber (p.obj e) := ⟨e, rfl⟩
  let eW := @weylGroup_stabilizer_mulEquiv_aut (p.obj e ⟶ p.obj e) (p.Fiber (p.obj e)) _
    (fiberTranslationMulAction hp (p.obj e)) (fiberTranslationMulAction_isPretransitive hp _) x₀
  eW.symm.trans
    (MulEquiv.cast (fiberTranslation_basepoint_stabilizer_eq_mapVertexGroup_range hp e))

/-- For a connected covering functor, the automorphism group of the
covering is canonically isomorphic to the Weyl group of the image subgroup
`p(π(E, e)) ≤ π(B, p.obj e)`. -/
noncomputable def autMulEquivWeylGroup
    [IsConnected E] (hp : Functor.IsCovering p) (e : E) :
    Aut (Over.mk p.toCatHom) ≃* Subgroup.weylGroup ((Functor.mapVertexGroup p e).range) :=
  (autMulEquivFiberAut hp e).trans
    (fiberAutMulEquivWeylGroup hp e)

/-- The Weyl-group equivalence evaluates on a covering automorphism by passing through its
automorphism of the fiber as a `π(B, p.obj e)`-set. -/
theorem autMulEquivWeylGroup_apply
    [IsConnected E] (hp : Functor.IsCovering p) (e : E)
    (α : Aut (Over.mk p.toCatHom)) :
    autMulEquivWeylGroup hp e α =
      fiberAutMulEquivWeylGroup hp e
        (autMulEquivFiberAut hp e α) := rfl

end IsCovering

namespace IsRegularCovering

/-- For a connected regular covering functor, the automorphism group of the covering is
canonically isomorphic to the quotient `π(B, p.obj e) / p(π(E, e))`. -/
noncomputable def autMulEquivQuotient [IsConnected E] {e : E}
    (hp : Functor.IsRegularCovering p e) :
    @MulEquiv (Aut (Over.mk p.toCatHom)) ((p.obj e ⟶ p.obj e) ⧸ (Functor.mapVertexGroup p e).range)
      inferInstance (@QuotientGroup.Quotient.group _ _ _ hp.normal_mapVertexGroup_range).toMul :=
  @MulEquiv.trans _ _ _ _ _
    (@QuotientGroup.Quotient.group _ _ _ hp.normal_mapVertexGroup_range).toMul
    (hp.isCovering.autMulEquivWeylGroup e)
    (@Subgroup.weylGroupMulEquivQuotientOfNormal _ _ _ hp.normal_mapVertexGroup_range)

/-- The regular covering equivalence evaluates by passing through the Weyl group and then the
quotient by the normal vertex-group image. -/
theorem autMulEquivQuotient_apply [IsConnected E] {e : E}
    (hp : Functor.IsRegularCovering p e) (α : Aut (Over.mk p.toCatHom)) :
    hp.autMulEquivQuotient α =
      @Subgroup.weylGroupMulEquivQuotientOfNormal _ _ _ hp.normal_mapVertexGroup_range
        (hp.isCovering.autMulEquivWeylGroup e α) := rfl

end IsRegularCovering

namespace IsUniversalCovering

/-- For a connected universal covering functor, the automorphism group of the covering is
canonically isomorphic to the base vertex group `π(B, p.obj e)`. -/
noncomputable def autMulEquivVertexGroup [IsConnected E] {e : E}
    (hp : Functor.IsUniversalCovering p e) :
    Aut (Over.mk p.toCatHom) ≃* (p.obj e ⟶ p.obj e) :=
  let normal := hp.isRegularCovering.normal_mapVertexGroup_range
  let quotientMul := (@QuotientGroup.Quotient.group _ _ _ normal).toMul
  @MulEquiv.trans _ _ _ _ quotientMul _ hp.isRegularCovering.autMulEquivQuotient
    (@MulEquiv.trans _ _ _ quotientMul _ _
      (@QuotientGroup.quotientMulEquivOfEq _ _ _ _ normal inferInstance hp.mapVertexGroup_range_eq_bot)
      QuotientGroup.quotientBot)

/-- The universal covering equivalence evaluates by specializing the regular covering quotient
along the equality `p(π(E, e)) = ⊥`. -/
theorem autMulEquivVertexGroup_apply [IsConnected E] {e : E}
    (hp : Functor.IsUniversalCovering p e) (α : Aut (Over.mk p.toCatHom)) :
    hp.autMulEquivVertexGroup α =
      QuotientGroup.quotientBot
        (@QuotientGroup.quotientMulEquivOfEq _ _ _ _
          hp.isRegularCovering.normal_mapVertexGroup_range inferInstance
          hp.mapVertexGroup_range_eq_bot (hp.isRegularCovering.autMulEquivQuotient α)) := rfl

end IsUniversalCovering

end CategoryTheory.Functor

end
