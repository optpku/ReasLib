/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completeness
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Reduction
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.IdealPower

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory
open CategoryTheory.Sheaf
open AlgebraicGeometry
open Opposite
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

/-- Sheaves of `Λ`-modules on the small pro-étale site of `X`. -/
abbrev ProetaleModuleSheaf (X : Scheme.{u}) (Λ : Type v) [CommRing Λ]
    [HasWeakSheafify (ProEt.topology X) (ModuleCat.{v} Λ)] :=
  Sheaf (ProEt.topology X) (ModuleCat.{v} Λ)

/-- The unbounded derived category of sheaves of `Λ`-modules on the small pro-étale site of `X`. -/
abbrev ProetaleDerived (X : Scheme.{u}) (Λ : Type v) [CommRing Λ]
    [HasWeakSheafify (ProEt.topology X) (ModuleCat.{v} Λ)]
    [Abelian (ProetaleModuleSheaf X Λ)]
    [HasDerivedCategory (ProetaleModuleSheaf X Λ)] :=
  DerivedCategory (ProetaleModuleSheaf X Λ)

namespace ProetaleDerived

/-- The constant sheaf of commutative rings with value `Λ` on `X_proétale`. -/
abbrev constantCoefficientRing (X : Scheme.{u}) (Λ : Type v) [CommRing Λ]
    [HasWeakSheafify (ProEt.topology X) CommRingCat.{v}] :
    Sheaf (ProEt.topology X) CommRingCat.{v} :=
  (constantSheaf (ProEt.topology X) CommRingCat.{v}).obj (CommRingCat.of Λ)

/-- The underlying ring sheaf of `constantCoefficientRing` is the constant `RingCat` sheaf
with value `Λ`. -/
def constantCoefficientRing_ringSheafIso (X : Scheme.{u}) (Λ : Type v) [CommRing Λ]
    [HasWeakSheafify (ProEt.topology X) CommRingCat.{v}]
    [HasWeakSheafify (ProEt.topology X) RingCat.{v}]
    [(ProEt.topology X).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
    [(ProEt.topology X).PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})] :
    Sheaf.ringSheafOfComm (constantCoefficientRing X Λ) ≅
      (constantSheaf (ProEt.topology X) RingCat.{v}).obj (RingCat.of Λ) :=
  (constantCommuteCompose (ProEt.topology X) (forget₂ CommRingCat.{v} RingCat.{v})).app
    (CommRingCat.of Λ)

variable {X : Scheme.{u}} {Λ : Type v} [CommRing Λ]
variable [HasWeakSheafify (ProEt.topology X) (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf (ProEt.topology X) (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{v} Λ))]

-- Local declaration justification (instance diamond): `Sheaf` is a `FullSubcategory`,
-- so `HasZeroMorphisms`/`Preadditive` are synthesized from that embedding, while
-- derived tensor and `mapDerivedCategory` are typed using `Abelian.toPreadditive`.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [-instance] Preadditive.fullSubcategory

section TensorReduction

variable [MonoidalCategory (Sheaf (ProEt.topology X) (ModuleCat.{v} Λ))]
variable [MonoidalPreadditive (Sheaf (ProEt.topology X) (ModuleCat.{v} Λ))]
variable [∀ (K L : CochainComplex (Sheaf (ProEt.topology X) (ModuleCat.{v} Λ)) ℤ),
  HomologicalComplex.HasMapBifunctor K L
    (curriedTensor (Sheaf (ProEt.topology X) (ModuleCat.{v} Λ))) (ComplexShape.up ℤ)]

end TensorReduction

variable [HasWeakSheafify (ProEt.topology X) CommRingCat.{v}]
variable [HasWeakSheafify (ProEt.topology X) RingCat.{v}]
variable [HasWeakSheafify (ProEt.topology X) AddCommGrpCat.{v}]
variable [(ProEt.topology X).WEqualsLocallyBijective RingCat.{v}]
variable [(ProEt.topology X).WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [(ProEt.topology X).HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [(ProEt.topology X).HasSheafCompose (forget₂ RingCat.{v} AddCommGrpCat.{v})]
variable [(ProEt.topology X).PreservesSheafification (forget₂ CommRingCat.{v} RingCat.{v})]
variable [UnivLE.{u + 1, v}]

/-- The sheafification map from the constant `Λ`-presheaf to `constantCoefficientRing`. -/
abbrev constantCoefficientToSheafify :
    (Functor.const X.ProEtᵒᵖ).obj (CommRingCat.of Λ) ⟶
      (constantCoefficientRing X Λ).obj :=
  toSheafify (ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj (CommRingCat.of Λ))

variable [LocallySmall
    (SheafOfModules (Sheaf.ringSheafOfComm (constantCoefficientRing X Λ)))]
variable [WellPowered
    (SheafOfModules (Sheaf.ringSheafOfComm (constantCoefficientRing X Λ)))]

/-- The constant ideal sheaf on `X_proétale` associated to `I ⊆ Λ`, as a subobject of the
structure module of `constantCoefficientRing`. -/
def constantCoefficientIdeal (I : Ideal Λ) :
    Subobject
      (SheafOfModules.RingedSite.unitModule (ProEt.topology X)
        (constantCoefficientRing X Λ)) :=
  SheafOfModules.Subobject.generatedBySections
    (SheafOfModules.RingedSite.unitModule (ProEt.topology X)
      (constantCoefficientRing X Λ))
    (fun p : X.ProEt × {a // a ∈ I} ↦ p.1)
    (fun p ↦
      ((forget₂ CommRingCat.{v} RingCat.{v}).map
        (constantCoefficientToSheafify.app (op p.1))).hom (p.2 : Λ))

end ProetaleDerived

end AlgebraicGeometry.Scheme
