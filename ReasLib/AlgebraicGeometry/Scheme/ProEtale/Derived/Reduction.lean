/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.PNat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.IdealPower
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ConstructibleTorFinite
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition

/-!
# Constructible pro-étale complexes and ideal-power reduction

Constructible complexes on a quasi-compact scheme admit uniform cohomological
and Tor-amplitude bounds, and their reductions descend to the étale site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ProEt
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProetaleDerived

variable {X : Scheme.{u}} {Λ : Type (u + 1)} [CommRing Λ]
variable [HasSheafify (ProEt.topology X) (ModuleCat.{u + 1} Λ)]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))]
variable [((ProEt.topology X).W (A := ModuleCat.{u + 1} Λ)).IsMonoidal]

section CanonicalTensor

-- Local declaration justification (instance diamond): module sheaves inherit
-- zero morphisms and addition from FullSubcategory, whereas the derived tensor
-- and exact derived functors use Abelian.toPreadditive. Suppress the embedding
-- instances only in this section so all dependent tensor hypotheses agree.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
  Preadditive.fullSubcategory

variable [MonoidalPreadditive (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))]
variable [∀ (A B : CochainComplex (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ)) ℤ),
  HomologicalComplex.HasMapBifunctor A B
    (curriedTensor (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))) (ComplexShape.up ℤ)]

variable [HasWeakSheafify (ProEt.topology X) CommRingCat.{u + 1}]
variable [HasWeakSheafify (ProEt.topology X) RingCat.{u + 1}]
variable [HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{u + 1}]
variable [(ProEt.topology X).WEqualsLocallyBijective RingCat.{u + 1}]
variable [(ProEt.topology X).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
variable [(ProEt.topology X).HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
variable [(ProEt.topology X).HasSheafCompose (forget₂ RingCat.{u + 1} AddCommGrpCat.{u + 1})]
variable [(ProEt.topology X).PreservesSheafification (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
variable [UnivLE.{u + 1, u + 1}]
variable [LocallySmall.{u + 1}
  (SheafOfModules.{u + 1} (ringSheafOfComm (constantCoefficientRing X Λ)))]
variable [WellPowered.{u + 1}
  (SheafOfModules.{u + 1} (ringSheafOfComm (constantCoefficientRing X Λ)))]

-- Slice Tor-dimension uses the structure-ring tensor on the constant coefficient sheaf.
variable [∀ U : X.ProEt,
  ((ProEt.topology X).over U).HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
variable [∀ U : X.ProEt, HasWeakSheafify ((ProEt.topology X).over U) AddCommGrpCat.{u + 1}]
variable [∀ U : X.ProEt,
  ((ProEt.topology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

variable [∀ U : X.ProEt, HasWeakSheafify ((ProEt.topology X).over U) (ModuleCat.{u + 1} Λ)]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{u + 1} Λ),
  (ProEt.baseChange f).op.HasLeftKanExtension P]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify (ProEt.topology Y) (ModuleCat.{u + 1} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{u + 1} Λ)]

variable [IsNoetherianRing Λ] (I : Ideal Λ)
variable [∀ n : ℕ, HasSheafify (ProEt.topology X) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))]
variable [∀ n : ℕ, HasDerivedCategory
  (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ))))]

variable [LocallySmall.{u + 1}
  (SheafOfModules.{u + 1} (ringSheafOfComm (constantCoefficientRing X (Λ ⧸ I ^ (1 : ℕ)))))]
variable [WellPowered.{u + 1}
  (SheafOfModules.{u + 1} (ringSheafOfComm (constantCoefficientRing X (Λ ⧸ I ^ (1 : ℕ)))))]

variable [∀ n : ℕ, ∀ Y : Scheme.{u},
  HasWeakSheafify (ProEt.topology Y) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))]
variable [∀ n : ℕ, ∀ (Y : Scheme.{u}) (U : Y.ProEt),
  HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))]
variable [∀ n : ℕ, ∀ {Y : Scheme.{u}} (f : Y ⟶ X)
    (P : X.ProEtᵒᵖ ⥤ ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ))),
  (ProEt.baseChange f).op.HasLeftKanExtension P]

variable (K : ProetaleDerived X Λ) 

variable [∀ n : ℕ+, ((ProEt.topology X).W
  (A := ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))).IsMonoidal]
variable [∀ n : ℕ+, MonoidalPreadditive
  (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ))))]
variable [∀ n : ℕ+, ∀ (A B : CochainComplex
    (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))) ℤ),
  HomologicalComplex.HasMapBifunctor A B
    (curriedTensor (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))))
    (ComplexShape.up ℤ)]

variable [∀ n : ℕ+, HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))]
variable [∀ n : ℕ+, ∀ Y : Scheme.{u},
  HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))]
variable [∀ n : ℕ+, ∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))]
variable [∀ n : ℕ+, ∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z)
    (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ))),
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ n : ℕ+, HasDerivedCategory
  (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ))))]
variable [∀ n : ℕ+, ∀ U : X.Etale,
  Abelian (Sheaf (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ))))]
variable [∀ n : ℕ+, ∀ U : X.Etale,
  HasDerivedCategory (Sheaf (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ))))]
variable [∀ n : ℕ+, ∀ U : X.Etale,
  ((X.smallEtaleTopology.over U).W (A := ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)))).IsMonoidal]
variable [∀ n : ℕ+, ∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (Λ ⧸ I ^ (n : ℕ)),
  (etaleToProEt X).op.HasLeftKanExtension F]

end CanonicalTensor

end AlgebraicGeometry.Scheme.ProetaleDerived
