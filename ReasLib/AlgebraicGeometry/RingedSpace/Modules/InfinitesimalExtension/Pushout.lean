/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.UnderlyingSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening

/-!
# Pushouts of infinitesimal extensions along morphisms of first-order thickenings

After identifying underlying spaces by the thickening homeomorphism, the middle sheaf of
the pushed-out infinitesimal extension is the abelian sheaf pushout of the transported inclusion
along the transported kernel comparison. The `𝒪_{X'₁}`-action is the unique descent of
the local-lift formula on the two pushout legs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ConcreteCategory CategoryTheory.Presheaf CategoryTheory.Presieve
open Opposite TopologicalSpace
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules
namespace InfinitesimalExtension

variable {X X1 X2 : RingedSpace.{u}} {i1 : X ⟶ X1}
variable [IsFirstOrderThickening i1]
variable {h : X1 ⟶ X2} [IsFirstOrderThickening (i1 ≫ h)]

/-- A morphism between two first-order thickenings of the same ringed space induces an
isomorphism of their underlying topological spaces. -/
def thickeningBaseIso (i1 : X ⟶ X1) [IsFirstOrderThickening i1]
    (h : X1 ⟶ X2) [IsFirstOrderThickening (i1 ≫ h)] : X1.carrier ≅ X2.carrier :=
  @asIso _ _ _ _ h.hom.base
    (IsIso.of_isIso_fac_left
      (show i1.hom.base ≫ h.hom.base = (i1 ≫ h).hom.base from rfl))

/-- Underlying abelian sheaves of `𝒪`-modules on a ringed space. -/
abbrev underlyingAbelian (Y : RingedSpace.{u}) :
    Y.Modules ⥤ Y.carrier.Sheaf AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf Y.ringCatSheaf

/-- Topological inverse image of abelian sheaves along the underlying continuous map of a
ringed-space morphism. For a morphism between first-order thickenings of the same ringed space,
this identifies abelian sheaves on the two homeomorphic spaces. -/
abbrev pullbackAlong (f : X1 ⟶ X2) :
    X2.carrier.Sheaf AddCommGrpCat.{u} ⥤ X1.carrier.Sheaf AddCommGrpCat.{u} :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} f.hom.base

/-- Open of `X'₂` corresponding to an open of `X'₁` under the homeomorphism `h`. -/
abbrev thickeningOpen (i1 : X ⟶ X1) [IsFirstOrderThickening i1]
    (h : X1 ⟶ X2) [IsFirstOrderThickening (i1 ≫ h)]
    (U : TopologicalSpace.Opens X1.carrier) : TopologicalSpace.Opens X2.carrier :=
  (TopologicalSpace.Opens.map (thickeningBaseIso i1 h).inv).obj U

/-- Comparison of `h_* (i₁_* M)` with the topological pushforward of the underlying
abelian sheaf of `i₁_* M`. -/
def toSheaf_pushforward (M : X1.Modules) :
    (underlyingAbelian X2).obj ((h _*).obj M) ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} h.hom.base).obj
        ((underlyingAbelian X1).obj M) :=
  𝟙 _

/-- Counit of the pullback-pushforward adjunction along `h.hom.base`. -/
def transportedCounit (M : X1.carrier.Sheaf AddCommGrpCat.{u}) :
    (pullbackAlong h).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} h.hom.base).obj M) ⟶ M :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} h.hom.base).counit.app M

/-- The transported comparison `𝒦₂ ⟶ 𝒦₁` of underlying abelian sheaves on `X'₁`. -/
def transportedκ {K1 K2 : X.Modules} (κ : K2 ⟶ K1) :
    (pullbackAlong h).obj ((underlyingAbelian X2).obj (((i1 ≫ h) _*).obj K2)) ⟶
      (underlyingAbelian X1).obj ((i1 _*).obj K1) :=
  (pullbackAlong h).map ((underlyingAbelian X2).map (((i1 ≫ h) _*).map κ)) ≫
    (pullbackAlong h).map ((underlyingAbelian X2).map ((pushforwardCompIso i1 h).hom.app K1)) ≫
      (pullbackAlong h).map (toSheaf_pushforward ((i1 _*).obj K1)) ≫
        transportedCounit ((underlyingAbelian X1).obj ((i1 _*).obj K1))

/-- Equality identifying `h⁻¹(h(U))` with `U` along `thickeningBaseIso`. -/
theorem thickeningOpen_preimage_eq (i1 : X ⟶ X1) [IsFirstOrderThickening i1]
    (h : X1 ⟶ X2) [IsFirstOrderThickening (i1 ≫ h)]
    (U : TopologicalSpace.Opens X1.carrier) :
    (TopologicalSpace.Opens.map h.hom.base).obj (thickeningOpen i1 h U) = U :=
  ((congrArg (fun f ↦ (TopologicalSpace.Opens.map f).obj U)
      ((thickeningBaseIso i1 h).hom_inv_id)).trans
    (TopologicalSpace.Opens.map_id_obj U))

/-- `h^♯` as a morphism of sections of structure sheaves along the homeomorphism `h`. -/
def hSharpHom (U : (TopologicalSpace.Opens X1.carrier)ᵒᵖ) :
    (X2.sheaf.obj).obj (op (thickeningOpen i1 h U.unop)) ⟶ (X1.sheaf.obj).obj U :=
  (h.hom.c).app (op (thickeningOpen i1 h U.unop)) ≫
    (X1.sheaf.obj).map (eqToHom (congrArg Opposite.op (thickeningOpen_preimage_eq i1 h U.unop)))

/-- `h^♯` applied to a section of `𝒪_{X'₂}` over the corresponding open, as a section of
`𝒪_{X'₁}`. -/
def hSharpSection (U : (TopologicalSpace.Opens X1.carrier)ᵒᵖ)
    (b : (X2.sheaf.obj).obj (op (thickeningOpen i1 h U.unop))) :
    (X1.sheaf.obj).obj U :=
  hom (hSharpHom U) b

/-- Difference `a - h^♯(b)` lies in `ker(i₁^♯)` exactly when `i₁^♯(a) = i₁^♯(h^♯(b))`. -/
theorem sub_mem_sectionIdeal_of_i1Sharp_eq (U : (TopologicalSpace.Opens X1.carrier)ᵒᵖ)
    (a : (X1.sheaf.obj).obj U)
    (b : (X2.sheaf.obj).obj (op (thickeningOpen i1 h U.unop)))
    (hb : (commRingSheafPushforwardMap i1).hom.app U a =
      (commRingSheafPushforwardMap i1).hom.app U (hSharpSection U b)) :
    a - hSharpSection U b ∈
      KernelIdeal.sectionIdeal (commRingSheafPushforwardMap i1) U :=
  RingHom.mem_ker.mpr
    ((map_sub ((commRingSheafPushforwardMap i1).hom.app U).hom a (hSharpSection U b)).trans
      (sub_eq_zero.mpr hb))

/-- Kernel-ideal section of `a - h^♯(b)`, built from the compatibility `i₁^♯(a) = i₁^♯(h^♯(b))`
by the canonical sections isomorphism with `RingHom.ker`. -/
def idealSectionOfDifference (U : (TopologicalSpace.Opens X1.carrier)ᵒᵖ)
    (a : (X1.sheaf.obj).obj U)
    (b : (X2.sheaf.obj).obj (op (thickeningOpen i1 h U.unop)))
    (hb : (commRingSheafPushforwardMap i1).hom.app U a =
      (commRingSheafPushforwardMap i1).hom.app U (hSharpSection U b)) :
    (kernelIdealSheaf i1).val.obj U :=
  hom (KernelIdeal.sectionsIso (commRingSheafPushforwardMap i1) U).inv
    ⟨a - hSharpSection U b, sub_mem_sectionIdeal_of_i1Sharp_eq U a b hb⟩

/-- Image of an open of `X'₁` under an open embedding of the thickening homeomorphism
equals `thickeningOpen`. -/
theorem isOpenEmbedding_functor_obj_eq_thickeningOpen
    (i1 : X ⟶ X1) [IsFirstOrderThickening i1]
    (h : X1 ⟶ X2) [IsFirstOrderThickening (i1 ≫ h)]
    (hf : Topology.IsOpenEmbedding h.hom.base)
    (U : TopologicalSpace.Opens X1.carrier) :
    hf.functor.obj U = thickeningOpen i1 h U :=
  TopologicalSpace.Opens.ext
    (((TopCat.homeoOfIso (thickeningBaseIso i1 h)).image_eq_preimage_symm
        (U : Set X1.carrier)).trans
      (Eq.symm (TopologicalSpace.Opens.map_coe (thickeningBaseIso i1 h).inv U)))

/-- The image of a section of `𝒪_{X'₁}` under `i₁^♯`, as a section of `i₁_* 𝒪_X`. -/
def i1SharpSection (i1 : X ⟶ X1) (U : (Opens X1.carrier)ᵒᵖ)
    (a : (X1.sheaf.obj).obj U) :
    ((Opens.map i1.hom.base).op ⋙ X.presheaf).obj U :=
  (commRingSheafPushforwardMap i1).hom.app U a

/-- The comparison `h^* (i₂_* 𝒦₂) ⟶ i₁_* 𝒦₁` of `𝒪_{X'₁}`-modules induced by `κ`. -/
public def transportedκModule {K1 K2 : X.Modules} (κ : K2 ⟶ K1) :
    (h ^*).obj (((i1 ≫ h) _*).obj K2) ⟶ (i1 _*).obj K1 :=
  (h ^*).map (((i1 ≫ h) _*).map κ) ≫
    (h ^*).map ((pushforwardCompIso i1 h).hom.app K1) ≫
      (pullbackPushforwardAdjunction h).counit.app ((i1 _*).obj K1)

/-! The canonical pushout extension and its functoriality. -/

end InfinitesimalExtension
end AlgebraicGeometry.RingedSpace.Modules
