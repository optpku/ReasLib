/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.Algebra.PolynomialSite.AbelianPresheaves
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.AlgebraicTopology.SimplicialObject.PolynomialAugmentation
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel and conormal sheaves on the polynomial site

The kernel presheaf is the abelian presheaf `𝒥 = Ker(O ⟶ underline{B})` and the
`underline{B}`-module sheaf `𝒥/𝒥²` on the polynomial presentation site, together with the presheaf map
`𝒥/𝒥² ⟶ Ω_{O/A} ⊗_O underline{B}`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped TensorProduct

noncomputable section

universe u

namespace CommAlgCat.Over.Polynomial.Site

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The kernel of a polynomial arrow `P ⟶ B`, as an abelian group. -/
def kernelObj (X : Algebra.PolynomialOver A B) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (RingHom.ker X.obj.hom.hom.toRingHom)

/-- The conormal module `J/J² ⊗_P B` of a polynomial arrow `P ⟶ B`, in the presence of the
induced `P`-algebra structure on `B`. -/
def conormalObjWith (X : Algebra.PolynomialOver A B) [Algebra X.obj.left B] :
    ModuleCat.{u} B :=
  ModuleCat.of B (B ⊗[X.obj.left] (RingHom.ker (algebraMap X.obj.left B)).Cotangent)

/-- The conormal module `J/J² ⊗_P B` of a polynomial arrow `P ⟶ B`. -/
def conormalObj (X : Algebra.PolynomialOver A B) : ModuleCat.{u} B :=
  @conormalObjWith A B _ _ _ X (algebraToBase X)

/-- The naive differential `J/J² ⊗_P B ⟶ Ω[P ⁄ A] ⊗[P] B` of a polynomial arrow, in the
presence of the induced `P`-algebra structure on `B`. -/
def conormalToOmegaAppWith (X : Algebra.PolynomialOver A B) [Algebra X.obj.left B] :
    conormalObjWith X ⟶ omegaSheafObjWith X :=
  ModuleCat.ofHom
    ((KaehlerDifferential.kerCotangentToTensor A X.obj.left B).liftBaseChange B)

/-- The naive differential `J/J² ⊗_P B ⟶ Ω[P ⁄ A] ⊗[P] B` of a polynomial arrow. -/
def conormalToOmegaApp (X : Algebra.PolynomialOver A B) :
    conormalObj X ⟶ omegaSheafObj X :=
  @conormalToOmegaAppWith A B _ _ _ X (algebraToBase X)

end CommAlgCat.Over.Polynomial.Site

open CategoryTheory.Limits Algebra Algebra.PolynomialSite
open CommAlgCat.Over.Polynomial.Site
open scoped CategoryTheory

universe q q'

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

section AbelianGroups

variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q'} AddCommGrpCat.{u}]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u})]

end AbelianGroups

section Modules

variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q'} (ModuleCat.{u} B)]
variable [HasDerivedCategory.{q} ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

end Modules

end Algebra.PolynomialSite
