/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Cover
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.MappingCocone.Triangle
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Mayer--Vietoris maps for derived sections

This leaf owns the canonical restriction maps and the two-term Mayer--Vietoris row attached to a
square in a site. Chapter files only reuse these declarations; derived comparison models and
K-injective calculations belong to their own reusable leaves.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris

section

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [IsGrothendieckAbelian.{max u v} (SiteAbelianSheafCat J)]

-- Local instance justification (search instability): Mathlib's explicit warning in
-- CategoryTheory/Abelian/Basic.lean notes that global registration breaks ModuleCat, Sheaf, and Free.
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The abelian-group-valued sections functor with its coefficient universe made explicit. -/
abbrev sectionsFunctor (U : C) :
    Sheaf J AddCommGrpCat.{max u v} ⥤ AddCommGrpCat.{max u v} :=
  siteAbelianSectionsFunctor J U

/-- The cochain-level sections functor used to construct derived restrictions. -/
@[stacks 0EVY "cochain sections functor for Mayer--Vietoris"]
abbrev sectionsToDerived (U : C) :
    CochainComplex (SiteAbelianSheafCat J) ℤ ⥤
      DerivedCategory AddCommGrpCat.{max u v} :=
  Functor.RightDerived.Cochain.toDerived (sectionsFunctor J U)

/-- Restriction of abelian-group-valued sections along `φ : U ⟶ V`. -/
@[stacks 0EVY "sections restriction"]
abbrev restriction {U V : C} (φ : U ⟶ V) :
    sectionsFunctor J V ⟶ sectionsFunctor J U :=
  Functor.whiskerLeft
    (sheafToPresheaf J AddCommGrpCat.{max u v})
    ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).map φ.op)

/-- The cochain-level restriction induced by `φ : U ⟶ V`. -/
@[stacks 0EVY "cochain sections restriction"]
abbrev restrictionToDerived {U V : C} (φ : U ⟶ V) :
    sectionsToDerived J V ⟶ sectionsToDerived J U :=
  Functor.whiskerRight
    (NatTrans.mapHomologicalComplex (restriction J φ) (ComplexShape.up ℤ))
    DerivedCategory.Q

/-- A commutative square in a category, bundled in the orientation used by Mayer--Vietoris
restriction maps. -/
structure Square (C : Type u) [Category.{v} C] where
  /-- The overlap object. -/
  E : C
  /-- The first object covering the target. -/
  Y : C
  /-- The second object covering the target. -/
  Z : C
  /-- The target object. -/
  X : C
  /-- The overlap map to `Y`. -/
  toY : E ⟶ Y
  /-- The overlap map to `Z`. -/
  toZ : E ⟶ Z
  /-- The map from `Y` to the target. -/
  inY : Y ⟶ X
  /-- The map from `Z` to the target. -/
  inZ : Z ⟶ X
  /-- Commutativity of the square. -/
  comm : toY ≫ inY = toZ ≫ inZ

namespace Square

/-- Bundle four maps and their commutative-square witness as a Mayer--Vietoris square. -/
def ofCommSq {C : Type u} [Category.{v} C]
    {E Y Z X : C} (toY : E ⟶ Y) (toZ : E ⟶ Z)
    (inY : Y ⟶ X) (inZ : Z ⟶ X)
    (h : CommSq toY toZ inY inZ) : Square C where
  E := E
  Y := Y
  Z := Z
  X := X
  toY := toY
  toZ := toZ
  inY := inY
  inZ := inZ
  comm := h.w

/-- A cochain model realizing the canonical Mayer--Vietoris row for `S` at `K`. -/
structure Realization (S : Square C)
    (K : DerivedCategory (SiteAbelianSheafCat J)) where
  /-- The single cochain complex representing the derived sheaf. -/
  complex : CochainComplex (SiteAbelianSheafCat J) ℤ
  /-- The chosen complex is K-injective. -/
  isKInjective : complex.IsKInjective
  /-- The chosen complex represents the derived object. -/
  represents : DerivedCategory.Q.obj complex ≅ K

namespace Realization

/-- The section complex obtained from one representative over an object. -/
noncomputable def sectionComplex (R : Realization J S K) (U : C) :
    CochainComplex AddCommGrpCat.{max u v} ℤ :=
  ((sectionsFunctor J U).mapHomologicalComplex (ComplexShape.up ℤ)).obj R.complex

/-- The cochain restriction map induced by a morphism of site objects. -/
noncomputable def restrictionMap (R : Realization J S K) {U V : C} (φ : U ⟶ V) :
    sectionComplex J R V ⟶ sectionComplex J R U :=
  (NatTrans.mapHomologicalComplex (restriction J φ) (ComplexShape.up ℤ)).app R.complex

/-- Construct a realization from an explicit K-injective representative. -/
noncomputable def ofKInjective (I : CochainComplex (SiteAbelianSheafCat J) ℤ)
    (hI : I.IsKInjective) (e : DerivedCategory.Q.obj I ≅ K) : Realization J S K :=
  { complex := I
    isKInjective := hI
    represents := e }

end Realization

namespace Realization

end Realization

end Square

end

end CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris

end
