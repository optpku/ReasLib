/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Functoriality
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Biproduct
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

/-!
# Product comparison of sheaf cotangent complexes

For homomorphisms `A ⟶ B` and `A ⟶ B'` of sheaves of rings, this module owns the canonical
comparison `L(B ⨯ B' / A) ⟶ L(B/A) ⊕ L(B'/A)` in `D(B ⨯ B')`, obtained by adjoining the two
functoriality maps along the product projections and assembling them by `biprod.lift`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open ComplexShape
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open scoped SheafOfModules.RingedSite.CotangentComplex

noncomputable section

universe u

namespace SheafOfModules.RingedSite.CotangentComplex

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]

/-- The morphism of `Under A` corresponding to first projection of a product of algebras. -/
def fstHom {A B B' : Sheaf J CommRingCat.{u}} (φ : A ⟶ B) (ψ : A ⟶ B') :
    Under.mk (prod.lift φ ψ) ⟶ Under.mk φ :=
  Under.homMk (prod.fst : B ⨯ B' ⟶ B) (prod.lift_fst φ ψ)

/-- The morphism of `Under A` corresponding to second projection of a product of algebras. -/
def sndHom {A B B' : Sheaf J CommRingCat.{u}} (φ : A ⟶ B) (ψ : A ⟶ B') :
    Under.mk (prod.lift φ ψ) ⟶ Under.mk ψ :=
  Under.homMk (prod.snd : B ⨯ B' ⟶ B') (prod.lift_snd φ ψ)

end SheafOfModules.RingedSite.CotangentComplex
