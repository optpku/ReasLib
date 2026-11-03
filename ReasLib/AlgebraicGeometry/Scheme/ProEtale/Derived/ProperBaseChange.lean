/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Reduction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleModuleComparison
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Proper base change

Proper base change for derived-complete complexes on small pro-étale sites.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.DerivedCategory
open ComplexShape
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProEt
open AlgebraicGeometry.Scheme.ProetaleDerived
open RingedSite.Hom.ModuleDerived
open RingedSite.ToposHom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable {Λ : Type (u + 1)} [CommRing Λ]
variable [UnivLE.{u + 1, u + 1}]
variable [∀ Z : Scheme.{u}, HasWeakSheafify (ProEt.topology Z) CommRingCat.{u + 1}]
variable [∀ Z : Scheme.{u}, HasWeakSheafify (ProEt.topology Z) RingCat.{u + 1}]
variable [∀ Z : Scheme.{u}, HasWeakSheafify (ProEt.topology Z) (Type (u + 1))]
variable [∀ Z : Scheme.{u}, HasWeakSheafify (ProEt.topology Z) AddCommGrpCat.{u + 1}]
variable [∀ Z : Scheme.{u},
    (ProEt.topology Z).HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
variable [∀ Z : Scheme.{u},
    (ProEt.topology Z).HasSheafCompose (CategoryTheory.forget RingCat.{u + 1})]
variable [∀ Z : Scheme.{u},
    (ProEt.topology Z).HasSheafCompose (forget₂ RingCat.{u + 1} AddCommGrpCat.{u + 1})]
variable [∀ Z : Scheme.{u},
    (ProEt.topology Z).PreservesSheafification (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
variable [∀ Z : Scheme.{u},
    (ProEt.topology Z).PreservesSheafification (CategoryTheory.forget RingCat.{u + 1})]
variable [∀ Z : Scheme.{u}, (ProEt.topology Z).WEqualsLocallyBijective RingCat.{u + 1}]
variable [∀ Z : Scheme.{u}, (ProEt.topology Z).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
variable [∀ Z : Scheme.{u}, HasGlobalSectionsFunctor (ProEt.topology Z) (Type (u + 1))]
variable [∀ Z : Scheme.{u},
    LocallySmall (SheafOfModules (Sheaf.ringSheafOfComm
      (constantCoefficientRing Z Λ)))]
variable [∀ Z : Scheme.{u},
    WellPowered (SheafOfModules (Sheaf.ringSheafOfComm
      (constantCoefficientRing Z Λ)))]
variable [∀ Z : Scheme.{u}, ∀ U : Z.ProEt,
    HasWeakSheafify ((ProEt.topology Z).over U) AddCommGrpCat.{u + 1}]
variable [∀ Z : Scheme.{u}, ∀ U : Z.ProEt,
    ((ProEt.topology Z).over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
variable [HasWeakSheafify (ProEt.topology X) (ModuleCat.{u + 1} Λ)]
variable [HasSheafify (ProEt.topology X) (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify (ProEt.topology X') (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify (ProEt.topology Y') (ModuleCat.{u + 1} Λ)]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))]
variable [Abelian (Sheaf (ProEt.topology X') (ModuleCat.{u + 1} Λ))]
variable [Abelian (Sheaf (ProEt.topology Y') (ModuleCat.{u + 1} Λ))]
variable [HasDerivedCategory (Sheaf (ProEt.topology X') (ModuleCat.{u + 1} Λ))]
variable [HasDerivedCategory (Sheaf (ProEt.topology Y') (ModuleCat.{u + 1} Λ))]
variable [CategoryWithHomology (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))]
variable [∀ P : Y.ProEtᵒᵖ ⥤ Type (u + 1), (baseChange f).op.HasLeftKanExtension P]

variable [∀ P : Y.ProEtᵒᵖ ⥤ Type (u + 1), (baseChange g).op.HasLeftKanExtension P]

variable [∀ P : Y'.ProEtᵒᵖ ⥤ Type (u + 1), (baseChange f').op.HasLeftKanExtension P]

variable [∀ P : X.ProEtᵒᵖ ⥤ Type (u + 1), (baseChange g').op.HasLeftKanExtension P]

variable [∀ P : Y.ProEtᵒᵖ ⥤ Type (u + 1), (baseChange (g' ≫ f)).op.HasLeftKanExtension P]

variable [∀ P : Y.ProEtᵒᵖ ⥤ Type (u + 1), (baseChange (f' ≫ g)).op.HasLeftKanExtension P]

variable [(baseChange f ⋙ baseChange g').IsContinuous
    (ProEt.topology Y) (ProEt.topology X')]
variable [(baseChange g ⋙ baseChange f').IsContinuous
    (ProEt.topology Y) (ProEt.topology X')]

end AlgebraicGeometry.Scheme.ProEt

end

end
