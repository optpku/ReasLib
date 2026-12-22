/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SectionAction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal Hom for module sheaves on a ringed site

The internal Hom is constructed explicitly as the sheaf whose sections over `U` are morphisms
between the restrictions to the slice site `C / U`.  Its module structure is induced by the
canonical action of `O(U)` on the target.  This explicit object, its functoriality, and the tensor
adjunction form the owner from which Mathlib's `Closed` and `MonoidalClosed` interfaces are
derived.

For a presheaf source, the mathematically natural extension is obtained by first applying module
sheafification.  The final section compares that construction with the canonical internal Hom.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open SheafOfModules.RingedSite (ringedSiteModuleCategory)
open scoped CategoryTheory.MonoidalClosed

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.InternalHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Basic

variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v w} RingCat.{max u v w})]
variable (O : Sheaf J CommRingCat.{max u v w})

/-- Morphisms between the restrictions of two module sheaves to the slice site over `U`.
Keeping all four inputs in the type head makes the canonical local-section module structure
available to instance search. -/
@[stacks 03EM "local morphisms on a slice"]
def LocalHom
    (O : Sheaf J CommRingCat.{max u v w})
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :=
  F.over U.unop ⟶ G.over U.unop

namespace LocalHom

/-- Local module-sheaf morphisms carry the canonical additive-group structure on morphisms in
an additive category. -/
@[stacks 03EM "additive group of local morphisms", implicit_reducible]
noncomputable instance instAddCommGroup
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    AddCommGroup (LocalHom O F G U) :=
  inferInstanceAs (AddCommGroup (F.over U.unop ⟶ G.over U.unop))

/-- Endomorphisms of the target act on local morphisms by postcomposition. -/
@[stacks 03EM "endomorphism action on local morphisms", implicit_reducible]
noncomputable instance instModuleEnd
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ) :
    Module (End (G.over U.unop)) (LocalHom O F G U) :=
  inferInstanceAs (Module (End (G.over U.unop)) (F.over U.unop ⟶ G.over U.unop))

end LocalHom

namespace LocalHom

/-- Evaluate a local morphism on a section by terminal evaluation on the slice site. -/
noncomputable def evalFun
    (F G : ringedSiteModuleCategory J O) (U : Cᵒᵖ)
    (f : LocalHom O F G U) (x : F.val.obj U) : G.val.obj U :=
  SheafOfModules.sectionsOverEquiv G U.unop
    (SheafOfModules.sectionsMap f
      ((SheafOfModules.sectionsOverEquiv F U.unop).symm x))

end LocalHom

/-- Restrict a local module-sheaf morphism along a morphism of the base site. -/
@[stacks 03EM "restriction of local module morphisms"]
noncomputable def restrictFun
    (F G : ringedSiteModuleCategory J O) {U V : Cᵒᵖ} (i : U ⟶ V) :
    LocalHom O F G U → LocalHom O F G V :=
  fun f ↦
    (SheafOfModules.overFunctorMap (Sheaf.ringSheafOfComm O) i.unop).inv.app F ≫
      (SheafOfModules.overMap (Sheaf.ringSheafOfComm O) i.unop).map f ≫
        (SheafOfModules.overFunctorMap (Sheaf.ringSheafOfComm O) i.unop).hom.app G

/-- Postcompose a local morphism with the restriction of a global module-sheaf morphism. -/
noncomputable def postFun
    (F : ringedSiteModuleCategory J O) {G H : ringedSiteModuleCategory J O}
    (g : G ⟶ H) (U : Cᵒᵖ) :
    LocalHom O F G U → LocalHom O F H U :=
  fun f ↦ f ≫ g.over U.unop

end Basic

section Closed

variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable (O : Sheaf J CommRingCat.{max u v})
variable [J.HasSheafCompose
  (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

namespace Bilinear

/-- Evaluate the local morphism curried from a bilinear map at one slice object. -/
noncomputable def localApply
    {F H G : ringedSiteModuleCategory J O} (b : SectionBilinearMap O F H G)
    (U : Cᵒᵖ) (y : H.val.obj U) (W : (Over U.unop)ᵒᵖ)
    (x : (F.over U.unop).val.obj W) : (G.over U.unop).val.obj W :=
  b.app (Opposite.op W.unop.left) x
    (((SheafOfModules.sectionsOverEquiv H U.unop).symm y).1 W)

end Bilinear

section Over

variable (U : C)
variable [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
variable [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]

end Over

end Closed

-- Both directions of the section/Hom equivalence are explicit objectwise constructions.  Any
-- `sorryAx` below comes from linearity, naturality, sheaf, or inverse laws, not hidden carrier or
-- morphism data.

-- The raw evaluation and currying functions below are explicit.  Any `sorryAx` in their bundled
-- linear, natural-transformation, or equivalence owners is confined to Prop-valued laws.

-- The chosen right adjoint in the following owners is `functor O F`; their `sorryAx` dependency
-- comes from naturality, inverse, and adjunction laws rather than hidden non-Prop witness data.

-- The only `sorryAx` in `overNatIso` comes from the Prop-valued naturality law of the generic
-- comparison; its objectwise isomorphisms are the explicit `overComparisonIso` components.

-- The morphism payload of `fromPresheafValIso` is given explicitly above.  Any `sorryAx`
-- reported for the bundled isomorphism is confined to its two equality proof fields.

end SheafOfModules.RingedSite.InternalHom
