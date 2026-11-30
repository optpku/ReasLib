/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.RingTheory.Ideal.LocallyNilpotent

/-!
# Thickenings of ringed spaces

A morphism of ringed spaces is a thickening when the underlying map is a homeomorphism, the
structure-sheaf map is locally surjective, and the kernel ideal sheaf is locally nilpotent.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace IdealSubobject

/-- A sheaf of ideals on a ringed space is locally nilpotent if every local section is locally
nilpotent. -/
def IsLocallyNilpotent {X : RingedSpace.{u}} (I : X.IdealSubobject) : Prop :=
  ∀ (U : Opens X) (s : X.presheaf.obj (op U)),
    s ∈ SheafOfModules.RingedSite.IdealSheaf.sections I (op U) →
      ∀ (x : X) (hx : x ∈ U), IsNilpotent (X.presheaf.germ U x hx s)

end IdealSubobject

/-- A morphism of ringed spaces is a thickening if it is a homeomorphism on underlying spaces,
the structure-sheaf map is locally surjective, and the kernel ideal sheaf is locally nilpotent. -/
class IsThickening {X X' : RingedSpace.{u}} (i : X ⟶ X') : Prop where
  /-- The underlying continuous map is an isomorphism of topological spaces. -/
  base_isIso : IsIso i.hom.base
  /-- The structure-sheaf map `i^♯ : 𝒪_{X'} ⟶ i_* 𝒪_X` is locally surjective. -/
  c_locallySurjective : TopCat.Presheaf.IsLocallySurjective i.hom.c
  /-- The kernel of `i^♯` is a locally nilpotent sheaf of ideals. -/
  kernel_locallyNilpotent : (Hom.kernelIdealSubobject i).IsLocallyNilpotent

/-- The category of ringed-space thickenings, with commutative squares as morphisms. -/
abbrev Thickening :=
  MorphismProperty.Arrow (@IsThickening : MorphismProperty RingedSpace.{u}) ⊤ ⊤

namespace Thickening

instance : Category.{u} Thickening.{u} :=
  MorphismProperty.Comma.instCategory (𝟭 RingedSpace.{u}) (𝟭 RingedSpace.{u})
    (@IsThickening : MorphismProperty RingedSpace.{u}) ⊤ ⊤

/-- Construct a bundled thickening from a ringed-space morphism carrying the thickening
property. -/
def of {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsThickening i] : Thickening.{u} :=
  MorphismProperty.Arrow.mk i (inferInstance : IsThickening i)

/-- Construct a morphism of thickenings from its maps on the closed spaces and ambient
spaces, together with their commutative-square equation. -/
def homMk {T U : Thickening.{u}} (f : T.left ⟶ U.left) (f' : T.right ⟶ U.right)
    (w : f ≫ U.hom = T.hom ≫ f') : T ⟶ U :=
  MorphismProperty.Arrow.homMk (A := T) (B := U) f f' w
    (MorphismProperty.top_apply f) (MorphismProperty.top_apply f')

/-- The kernel ideal sheaf of a bundled thickening: `ℐ = Ker(i^♯)` on the source and
`𝒥 = Ker(t^♯)` on the target. -/
noncomputable abbrev ker (T : Thickening.{u}) : T.right.IdealSubobject :=
  Hom.kernelIdealSubobject T.hom

namespace Hom

set_option maxHeartbeats 800000 in
/-- The pulled-back kernel `(f')^* 𝒥` factors through `ℐ = Ker(i^♯)` as subobjects of
`𝒪_{X'}`. -/
theorem idealMap_factors {T U : Thickening.{u}} (g : T ⟶ U) :
    (ker T).Factors ((ker U).pullbackMap g.right) := by
  apply CategoryTheory.Limits.kernelSubobject_factors
  apply (RingedSpace.Hom.pullbackPushforwardAdjunction g.right).homEquiv _ _ |>.injective
  simp only [IdealSubobject.pullbackMap, Category.assoc]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  let φ := RingedSpace.Hom.toRingCatSheafHom g.right
  let adj := RingedSpace.Hom.pullbackPushforwardAdjunction g.right
  letI : (SheafOfModules.pushforward.{u} φ).IsRightAdjoint := adj.isRightAdjoint
  have unitComparison :
      adj.homEquiv (SheafOfModules.unit U.right.ringCatSheaf)
        (SheafOfModules.unit T.right.ringCatSheaf)
        (SheafOfModules.pullbackObjUnitToUnit φ) =
      SheafOfModules.unitToPushforwardObjUnit φ :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ
  change (ker U).arrow ≫
      adj.homEquiv (SheafOfModules.unit U.right.ringCatSheaf)
        (SheafOfModules.unit T.right.ringCatSheaf)
        (SheafOfModules.pullbackObjUnitToUnit φ) ≫
      (RingedSpace.Hom.pushforward g.right).map
        (SheafOfModules.RingedSite.KernelIdeal.map
          (RingedSpace.Hom.commRingSheafPushforwardMap T.hom)) = _
  rw [unitComparison, Adjunction.homEquiv_unit]
  change _ = adj.unit.app (ker U).toModule ≫ 0
  rw [CategoryTheory.Limits.comp_zero]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro openSet
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro localSection
  change T.hom.hom.c.app _
    (g.right.hom.c.app openSet ((ker U).arrow.val.app openSet localSection)) = 0
  have killed : U.hom.hom.c.app openSet
      ((ker U).arrow.val.app openSet localSection) = 0 := by
    exact congrArg (fun morphism => (morphism.val.app openSet).hom localSection)
      (CategoryTheory.Limits.kernelSubobject_arrow_comp
        (SheafOfModules.RingedSite.KernelIdeal.map
          (RingedSpace.Hom.commRingSheafPushforwardMap U.hom)))
  have square := SheafedSpace.congr_hom_app
    (MorphismProperty.Arrow.w g).symm openSet
  rw [SheafedSpace.comp_hom_c_app, SheafedSpace.comp_hom_c_app] at square
  have evaluated := ConcreteCategory.congr_hom square
    ((ker U).arrow.val.app openSet localSection)
  change T.hom.hom.c.app _
      (g.right.hom.c.app openSet ((ker U).arrow.val.app openSet localSection)) =
    T.left.presheaf.map _ (g.left.hom.c.app _
      (U.hom.hom.c.app openSet ((ker U).arrow.val.app openSet localSection))) at evaluated
  rw [killed] at evaluated
  refine evaluated.trans ?_
  change (T.left.presheaf.map _).hom
    ((g.left.hom.c.app ((Opens.map U.hom.hom.base).op.obj openSet)).hom 0) = 0
  simp only [map_zero]

/-- The comparison `(f')^* 𝒥 ⟶ ℐ` induced by `(f')^♯` on the target kernel. -/
noncomputable def idealMap {T U : Thickening.{u}} (g : T ⟶ U) :
    (RingedSpace.Hom.pullback g.right).obj (ker U).toModule ⟶ (ker T).toModule :=
  (ker T).factorThru ((ker U).pullbackMap g.right) (idealMap_factors g)

end Hom

end Thickening

end AlgebraicGeometry.RingedSpace
