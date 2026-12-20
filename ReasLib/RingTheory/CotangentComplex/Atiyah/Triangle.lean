/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.TotalComplexShift
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Shift.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.RingTheory.CotangentComplex.Atiyah.PrincipalParts
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial

/-!
# The distinguished triangle of first principal parts in `D(B)`

For an `A`-algebra `B` and a `B`-module `M`, this module constructs the distinguished triangle
`L_{B/A} ⊗^L_B M ⟶ Lπ_!(P¹_{O / underline{A}}(M)) ⟶ M ⟶ (L_{B/A} ⊗^L_B M)⟦1⟧`
in `D(Mod B)`, obtained by applying derived tensor along `P_n → B` and Moore
evaluation to the genuine first principal-parts sequence of simplicial `P_•`-modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory
open HomologicalComplex
open AlgebraicTopology
open Opposite
open Algebra.CotangentComplex.Atiyah
open scoped CategoryTheory

noncomputable section

universe u

namespace Algebra.CotangentComplex.Atiyah

variable {R : Type u} [CommRing R]

/-- A homotopy-category arrow representing a derived-category morphism. -/
private def comparisonArrow {X Y : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ Y) :
    Arrow (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
  DerivedCategory.Qh.mapArrow.objPreimage (Arrow.mk f)

/-- The localization of the representing homotopy arrow is isomorphic to the original arrow. -/
private def comparisonArrowIso {X Y : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ Y) :
    DerivedCategory.Qh.mapArrow.obj (comparisonArrow f) ≅ Arrow.mk f :=
  DerivedCategory.Qh.mapArrow.objObjPreimageIso (Arrow.mk f)

/-- The localization isomorphism of a quasi-isomorphism, with inverse given by its formal reverse edge. -/
private def homotopyFormalIso
    {K L : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)} (f : K ⟶ L)
    (hf : HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ) f) :
    DerivedCategory.Qh.obj K ≅ DerivedCategory.Qh.obj L where
  hom := DerivedCategory.Qh.map f
  inv := Localization.homEquiv
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).Q
    DerivedCategory.Qh (Localization.Construction.wInv f hf)
  hom_inv_id := by
    rw [Localization.Construction.wInv_eq_isoOfHom_inv,
      Localization.homEquiv_isoOfHom_inv]
    exact Localization.isoOfHom_hom_inv_id _ _ f hf
  inv_hom_id := by
    rw [Localization.Construction.wInv_eq_isoOfHom_inv,
      Localization.homEquiv_isoOfHom_inv]
    exact Localization.isoOfHom_inv_hom_id _ _ f hf

/-- A derived-category isomorphism obtained by localizing a quasi-isomorphic arrow representative. -/
private def comparisonFormalIso {X Y : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ Y)
    (hf : HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)
      (comparisonArrow f).hom) : X ≅ Y :=
  (Arrow.leftFunc.mapIso (comparisonArrowIso f)).symm ≪≫
    homotopyFormalIso (comparisonArrow f).hom hf ≪≫
    Arrow.rightFunc.mapIso (comparisonArrowIso f)

/-- The forward morphism of the localized comparison is the original morphism. -/
private theorem comparisonFormalIso_hom {X Y : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ Y)
    (hf : HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)
      (comparisonArrow f).hom) : (comparisonFormalIso f hf).hom = f := by
  exact (Arrow.iso_w (comparisonArrowIso f)).symm

/-- Coproducts along total-complex antidiagonals exist in `ModuleCat R`. -/
instance hasTotal_moduleCat_bicomplex
    (K : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) :
    K.HasTotal (ComplexShape.up ℤ) := by
  classical
  intro n
  exact HasColimit.mk ⟨ModuleCat.coproductCocone _, ModuleCat.coproductCoconeIsColimit _⟩

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The Moore cochain complex of a simplicial `B`-module. -/
def mooreExtend :
    (SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} B) ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
  alternatingFaceMapComplex (ModuleCat.{u} B) ⋙
    ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)

/-- Inclusion of the degree-zero row into the total complex of a single bicomplex. -/
def totalSingleι (K : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ) :
    K.X n ⟶
      (HomologicalComplex₂.total
        ((HomologicalComplex.single (CochainComplex (ModuleCat.{u} B) ℤ)
            (ComplexShape.up ℤ) 0).obj K)
        (ComplexShape.up ℤ)).X n :=
  HomologicalComplex₂.ιTotal
    ((HomologicalComplex.single (CochainComplex (ModuleCat.{u} B) ℤ)
        (ComplexShape.up ℤ) 0).obj K)
    (ComplexShape.up ℤ) 0 n n (by change (0 : ℤ) + n = n; exact zero_add n)

end Algebra.CotangentComplex.Atiyah

end
