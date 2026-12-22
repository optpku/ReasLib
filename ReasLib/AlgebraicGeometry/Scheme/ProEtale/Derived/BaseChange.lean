/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SectionAction
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.Module.Internal.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.ObjectProperty.Reflector
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import Mathlib.Algebra.Homology.BifunctorShift
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Left
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Completed derived base change on small pro-étale sites

Constant-coefficient morphisms of ringed topoi attached to scheme morphisms, the
restricted derived-complete pushforward and completed pullback, and the canonical
comparison `Lg_comp^* Rf_* K ⟶ Rf'_* L(g')_comp^* K`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open CategoryTheory.MorphismOfTopoiIn
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProetaleDerived
open RingedSite
open RingedSite.Hom
open SheafOfModules.RingedSite
open CategoryTheory.Sheaf.InternalModule

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.ProEt

/-- The constant coefficient ideal sheaf of `I` on a specified scheme. -/
def coefficientIdeal (Z : Scheme.{u}) (Λ : Type v) [CommRing Λ] (I : Ideal Λ)
    [HasWeakSheafify (topology Z) CommRingCat.{v}]
    [HasWeakSheafify (topology Z) RingCat.{v}]
    [HasWeakSheafify (topology Z) AddCommGrpCat.{v}]
    [(topology Z).WEqualsLocallyBijective RingCat.{v}]
    [(topology Z).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [(topology Z).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
    [(topology Z).HasSheafCompose (forget₂ RingCat.{v} AddCommGrpCat.{v})]
    [(topology Z).PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
    [UnivLE.{u + 1, v}]
    [LocallySmall
        (SheafOfModules (ringSheafOfComm (constantCoefficientRing Z Λ)))]
    [WellPowered
        (SheafOfModules (ringSheafOfComm (constantCoefficientRing Z Λ)))] :
    Subobject (unitModule (topology Z) (constantCoefficientRing Z Λ)) :=
  (constantCoefficientIdeal :
      Ideal Λ → Subobject (unitModule (topology Z) (constantCoefficientRing Z Λ))) I

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type v) [CommRing Λ]
variable [HasWeakSheafify (topology X) CommRingCat.{v}]
variable [HasWeakSheafify (topology Y) CommRingCat.{v}]
variable [HasWeakSheafify (topology X) RingCat.{v}]
variable [HasWeakSheafify (topology Y) RingCat.{v}]
variable [HasWeakSheafify (topology X) (Type v)]
variable [HasWeakSheafify (topology Y) (Type v)]
variable [(topology X).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology Y).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology X).HasSheafCompose (CategoryTheory.forget RingCat.{v})]
variable [(topology Y).HasSheafCompose (CategoryTheory.forget RingCat.{v})]
variable [(topology X).PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology Y).PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology X).PreservesSheafification (CategoryTheory.forget RingCat.{v})]
variable [(topology Y).PreservesSheafification (CategoryTheory.forget RingCat.{v})]
variable [HasGlobalSectionsFunctor (topology X) (Type v)]
variable [HasGlobalSectionsFunctor (topology Y) (Type v)]
variable [∀ P : Y.ProEtᵒᵖ ⥤ Type v, (baseChange f).op.HasLeftKanExtension P]

variable [UnivLE.{u + 1, v}]
variable [HasWeakSheafify (topology X) AddCommGrpCat.{v}]
variable [HasWeakSheafify (topology Y) AddCommGrpCat.{v}]
variable [(topology X).WEqualsLocallyBijective RingCat.{v}]
variable [(topology Y).WEqualsLocallyBijective RingCat.{v}]
variable [(topology X).WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [(topology Y).WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [(topology X).HasSheafCompose (forget₂ RingCat.{v} AddCommGrpCat.{v})]
variable [(topology Y).HasSheafCompose (forget₂ RingCat.{v} AddCommGrpCat.{v})]
variable [LocallySmall
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing X Λ)))]
variable [LocallySmall
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing Y Λ)))]
variable [WellPowered
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing X Λ)))]
variable [WellPowered
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing Y Λ)))]

variable [∀ U : X.ProEt, HasWeakSheafify ((topology X).over U) AddCommGrpCat.{v}]
variable [∀ U : X.ProEt, ((topology X).over U).WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [∀ U : Y.ProEt, HasWeakSheafify ((topology Y).over U) AddCommGrpCat.{v}]
variable [∀ U : Y.ProEt, ((topology Y).over U).WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- Site-level base change along a cartesian square of schemes. -/
def baseChangeSquareIso {X' Y' : Scheme.{u}}
    (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (h_cart : IsPullback g' f' f g) :
    baseChange f ⋙ baseChange g' ≅ baseChange g ⋙ baseChange f' :=
  (baseChange_comp g' f).symm ≪≫
    eqToIso (congrArg baseChange h_cart.w) ≪≫
    baseChange_comp f' g

variable [HasWeakSheafify (topology X) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf (topology X) (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf (topology X) (ModuleCat.{v} Λ))]

section CompAlong
variable {Z : Scheme.{u}} (h : Z ⟶ X)
variable [HasWeakSheafify (topology Z) CommRingCat.{v}]
variable [HasWeakSheafify (topology Z) RingCat.{v}]
variable [HasWeakSheafify (topology Z) (Type v)]
variable [(topology Z).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology Z).HasSheafCompose (CategoryTheory.forget RingCat.{v})]
variable [(topology Z).PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology Z).PreservesSheafification (CategoryTheory.forget RingCat.{v})]
variable [HasGlobalSectionsFunctor (topology Z) (Type v)]
variable [∀ P : X.ProEtᵒᵖ ⥤ Type v, (baseChange h).op.HasLeftKanExtension P]

variable [∀ P : Y.ProEtᵒᵖ ⥤ Type v, (baseChange (h ≫ f)).op.HasLeftKanExtension P]

end CompAlong

variable {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable [HasWeakSheafify (topology X') CommRingCat.{v}]
variable [HasWeakSheafify (topology Y') CommRingCat.{v}]
variable [HasWeakSheafify (topology X') RingCat.{v}]
variable [HasWeakSheafify (topology Y') RingCat.{v}]
variable [HasWeakSheafify (topology X') (Type v)]
variable [HasWeakSheafify (topology Y') (Type v)]
variable [(topology X').HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology Y').HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology X').HasSheafCompose (CategoryTheory.forget RingCat.{v})]
variable [(topology Y').HasSheafCompose (CategoryTheory.forget RingCat.{v})]
variable [(topology X').PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology Y').PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(topology X').PreservesSheafification (CategoryTheory.forget RingCat.{v})]
variable [(topology Y').PreservesSheafification (CategoryTheory.forget RingCat.{v})]
variable [HasGlobalSectionsFunctor (topology X') (Type v)]
variable [HasGlobalSectionsFunctor (topology Y') (Type v)]
variable [∀ P : Y.ProEtᵒᵖ ⥤ Type v, (baseChange g).op.HasLeftKanExtension P]

variable [∀ P : Y'.ProEtᵒᵖ ⥤ Type v, (baseChange f').op.HasLeftKanExtension P]

variable [∀ P : X.ProEtᵒᵖ ⥤ Type v, (baseChange g').op.HasLeftKanExtension P]

variable [(baseChange f ⋙ baseChange g').IsContinuous (topology Y) (topology X')]
variable [(baseChange g ⋙ baseChange f').IsContinuous (topology Y) (topology X')]

variable [HasWeakSheafify (topology X') AddCommGrpCat.{v}]
variable [HasWeakSheafify (topology Y') AddCommGrpCat.{v}]
variable [(topology X').WEqualsLocallyBijective RingCat.{v}]
variable [(topology Y').WEqualsLocallyBijective RingCat.{v}]
variable [(topology X').WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [(topology Y').WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [(topology X').HasSheafCompose (forget₂ RingCat.{v} AddCommGrpCat.{v})]
variable [(topology Y').HasSheafCompose (forget₂ RingCat.{v} AddCommGrpCat.{v})]

variable [∀ P : Y.ProEtᵒᵖ ⥤ Type v, (baseChange (g' ≫ f)).op.HasLeftKanExtension P]

variable [∀ P : Y.ProEtᵒᵖ ⥤ Type v, (baseChange (f' ≫ g)).op.HasLeftKanExtension P]

variable [HasWeakSheafify (topology X') (ModuleCat.{v} Λ)]
variable [HasWeakSheafify (topology Y') (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf (topology X') (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf (topology Y') (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf (topology X') (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf (topology Y') (ModuleCat.{v} Λ))]
variable [LocallySmall
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing X' Λ)))]
variable [LocallySmall
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing Y' Λ)))]
variable [WellPowered
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing X' Λ)))]
variable [WellPowered
    (SheafOfModules (ringSheafOfComm (constantCoefficientRing Y' Λ)))]
variable [∀ U : X'.ProEt, HasWeakSheafify ((topology X').over U) AddCommGrpCat.{v}]
variable [∀ U : X'.ProEt, ((topology X').over U).WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [∀ U : Y'.ProEt, HasWeakSheafify ((topology Y').over U) AddCommGrpCat.{v}]
variable [∀ U : Y'.ProEt, ((topology Y').over U).WEqualsLocallyBijective AddCommGrpCat.{v}]

end AlgebraicGeometry.Scheme.ProEt
