/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.EpiMono
public import ReasLib.Algebra.Category.Ring.Factorization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Change of rings for sheaves of modules

This file owns the same-site extension/restriction-of-scalars adjunction. It also lifts the
presheaf-level Hom equivalence for a locally surjective map of ring sheaves and packages its
inverse as reusable `Functor.FullyFaithful` data. The neutral `RingCat` range factorization used
by the sheaf epi API is supplied by `ReasLib.Algebra.Category.Ring.Factorization`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z u' v'

namespace SheafOfModules

section Pullback

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}

end Pullback

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R R' : Sheaf J RingCat.{w}}

namespace ChangeOfRings

variable (α : R ⟶ R')

/-- A same-site morphism of ring sheaves in the identity-pushforward form used by the
module-sheaf pullback API. -/
noncomputable abbrev homOverId :
    R ⟶ ((Functor.id C).sheafPushforwardContinuous RingCat.{w} J J).obj R' :=
  α ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app R'

/-- Pushing module sheaves forward along `homOverId α` is canonically the same as
restricting scalars along `α`. -/
noncomputable def pushforwardIso :
    pushforward.{z} (homOverId α) ≅ restrictScalars.{z} α :=
  Iso.refl _

/-- Restriction of scalars is a right adjoint whenever its identity-site presentation is. -/
noncomputable instance restrictScalarsIsRightAdjoint
    [(pushforward.{z} (homOverId α)).IsRightAdjoint] :
    (restrictScalars.{z} α).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (pushforwardIso α)

/-- Extension of scalars for module sheaves along a same-site map of ring sheaves. -/
noncomputable def extendScalars [(restrictScalars.{z} α).IsRightAdjoint] :
    SheafOfModules.{z} R ⥤ SheafOfModules.{z} R' :=
  (restrictScalars.{z} α).leftAdjoint

/-- Extension of scalars for module sheaves is left adjoint to restriction of scalars. -/
@[stacks 03CZ]
noncomputable def extendRestrictAdjunction
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint] :
    extendScalars (R := R) (R' := R') α ⊣
      restrictScalars.{z} (R := R) (R' := R') α :=
  Adjunction.ofIsRightAdjoint
    (restrictScalars.{z} (R := R) (R' := R') α)

/-- The canonical Hom equivalence for extension and restriction of scalars on module sheaves. -/
noncomputable def extendRestrictHomEquiv
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint]
    (M : SheafOfModules.{z} R) (N : SheafOfModules.{z} R') :
    ((extendScalars (R := R) (R' := R') α).obj M ⟶ N) ≃
      (M ⟶ (restrictScalars (R := R) (R' := R') α).obj N) :=
  (extendRestrictAdjunction (R := R) (R' := R') α).homEquiv M N

/-- Any other left adjoint to restriction of scalars is canonically isomorphic to
`extendScalars α`. -/
@[stacks 03CZ "uniqueness of module-sheaf scalar extension"]
noncomputable def extendScalarsIso {F : SheafOfModules.{z} R ⥤ SheafOfModules.{z} R'}
    (adj : F ⊣ restrictScalars.{z} (R := R) (R' := R') α)
    [(restrictScalars.{z} (R := R) (R' := R') α).IsRightAdjoint] :
    F ≅ extendScalars (R := R) (R' := R') α :=
  Adjunction.leftAdjointUniq adj
    (extendRestrictAdjunction (R := R) (R' := R') α)

/-- Same-site pullback along `homOverId α` is canonically extension of scalars along `α`. -/
noncomputable def pullbackIso [(pushforward.{z} (homOverId α)).IsRightAdjoint] :
    pullback.{z} (homOverId α) ≅ extendScalars α :=
  extendScalarsIso α
    ((pullbackPushforwardAdjunction (homOverId α)).ofNatIsoRight (pushforwardIso α))

end ChangeOfRings

/-- The forward map on Hom-sets induced by restriction of scalars along a locally surjective
map of sheaves of rings. -/
noncomputable def restrictHomMapOfIsLocallySurjective
    (α : R ⟶ R') {M N : SheafOfModules.{z} R'} [Sheaf.IsLocallySurjective α]
    (f : M ⟶ N) :
    (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N :=
  ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective α.hom N.isSheaf) f.val⟩

/-- The inverse map on Hom-sets induced by restriction of scalars along a locally surjective
map of sheaves of rings. -/
noncomputable def restrictHomPreimageOfIsLocallySurjective
    (α : R ⟶ R') {M N : SheafOfModules.{z} R'} [Sheaf.IsLocallySurjective α]
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) : M ⟶ N :=
  ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective α.hom N.isSheaf).symm g.val⟩

/-- The underlying morphism of additive presheaves of a morphism between restrictions of
`R'`-module sheaves.  Its components are definitionally the components of the given morphism. -/
noncomputable def restrictScalarsUnderlyingHom
    (α : R ⟶ R') {M N : SheafOfModules.{z} R'}
    (g : (restrictScalars.{z} α).obj M ⟶ (restrictScalars.{z} α).obj N) :
    M.val.presheaf ⟶ N.val.presheaf :=
  (PresheafOfModules.toPresheaf R.obj).map g.val

end SheafOfModules
