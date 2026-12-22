/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Sites.SheafHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SectionAction
import Mathlib.Tactic.CrossRefAttribute

/-!
# The abelian-sheaf-valued dual functor

Let `O` be a sheaf of commutative rings and let `𝒥` be a sheaf of abelian groups. The
abelian dual of an `O`-module sheaf `F` is the sheaf
`U ↦ Hom(F|U, 𝒥|U)` of morphisms of underlying abelian sheaves. Its `O(U)`-module
structure is induced by precomposition with the action of local sections on `F|U`.

This construction is separate from the internal Hom of two `O`-module sheaves: the target
`𝒥` need not carry an `O`-module structure.

The coefficient sheaf `O` may live in an independent universe. Module sheaves and the dual
target live in `max u v z`, which contains the object and morphism universes of the site and a
chosen target universe `z`.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.AbelianDual

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{max u v z}]
variable (O : Sheaf J CommRingCat.{w})

/-- The underlying abelian sheaf of a module sheaf on a ringed site. -/
noncomputable abbrev underlying :
    ringedSiteModuleCategory.{u, v, max u v z, w} J O ⥤ Sheaf J AddCommGrpCat.{max u v z} :=
  SheafOfModules.toSheaf (Sheaf.ringSheafOfComm O)

/-- Local abelian-sheaf morphisms from the restriction of `F` to the restriction of `𝒥`. -/
@[stacks 01DR "local abelian dual"]
def LocalHom (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) :=
  (SheafOfModules.toSheaf ((Sheaf.ringSheafOfComm O).over U.unop)).obj (F.over U.unop) ⟶
    𝒥.over U.unop

namespace LocalHom

/-- Local abelian duals inherit the additive group structure on morphisms of abelian sheaves. -/
@[implicit_reducible]
noncomputable instance instAddCommGroup
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) :
    AddCommGroup (LocalHom O 𝒥 F U) :=
  inferInstanceAs (AddCommGroup
    ((SheafOfModules.toSheaf ((Sheaf.ringSheafOfComm O).over U.unop)).obj (F.over U.unop) ⟶
      𝒥.over U.unop))

/-- Endomorphisms of the source act on local abelian duals by precomposition. -/
@[implicit_reducible]
noncomputable instance instModuleEnd
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) :
    Module
      (End ((SheafOfModules.toSheaf ((Sheaf.ringSheafOfComm O).over U.unop)).obj
        (F.over U.unop)))ᵐᵒᵖ
      (LocalHom O 𝒥 F U) :=
  inferInstanceAs (Module
    (End ((SheafOfModules.toSheaf ((Sheaf.ringSheafOfComm O).over U.unop)).obj
      (F.over U.unop)))ᵐᵒᵖ
    (((SheafOfModules.toSheaf ((Sheaf.ringSheafOfComm O).over U.unop)).obj
      (F.over U.unop)) ⟶ 𝒥.over U.unop))

end LocalHom

/-- Restrict a local abelian dual along a morphism in the base site. -/
@[stacks 01DR "restriction of local abelian duals"]
noncomputable def restrictFun
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) {U V : Cᵒᵖ} (i : U ⟶ V) :
    LocalHom O 𝒥 F U → LocalHom O 𝒥 F V :=
  fun f ↦
    (SheafOfModules.toSheaf ((Sheaf.ringSheafOfComm O).over V.unop)).map
        ((SheafOfModules.overFunctorMap (Sheaf.ringSheafOfComm O) i.unop).inv.app F) ≫
      (J.overMapPullback AddCommGrpCat.{max u v z} i.unop).map f ≫
        (Sheaf.pushforwardOverMapIso 𝒥 i.unop).hom

/-- Restriction of local abelian duals preserves addition. -/
theorem restrictFun_add
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) {U V : Cᵒᵖ} (i : U ⟶ V)
    (f g : LocalHom O 𝒥 F U) :
    restrictFun O 𝒥 F i (f + g) =
      restrictFun O 𝒥 F i f + restrictFun O 𝒥 F i g := by
  apply Sheaf.hom_ext
  ext W x
  change (f + g).hom.app ((Over.map i.unop).op.obj W) x =
    f.hom.app ((Over.map i.unop).op.obj W) x +
      g.hom.app ((Over.map i.unop).op.obj W) x
  rfl

/-- Precompose a local abelian dual with the restriction of a module-sheaf morphism. -/
noncomputable def preFun
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    {F G : ringedSiteModuleCategory.{u, v, max u v z, w} J O} (f : F ⟶ G) (U : Cᵒᵖ) :
    LocalHom O 𝒥 G U → LocalHom O 𝒥 F U :=
  fun g ↦
    (SheafOfModules.toSheaf ((Sheaf.ringSheafOfComm O).over U.unop)).map (f.over U.unop) ≫ g

/-- Precomposition of local abelian duals preserves addition. -/
theorem preFun_add
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    {F G : ringedSiteModuleCategory.{u, v, max u v z, w} J O} (f : F ⟶ G) (U : Cᵒᵖ)
    (g h : LocalHom O 𝒥 G U) :
    preFun O 𝒥 f U (g + h) = preFun O 𝒥 f U g + preFun O 𝒥 f U h := by
  unfold preFun
  exact Preadditive.comp_add _ _ _ _ _ _

end SheafOfModules.RingedSite.AbelianDual
