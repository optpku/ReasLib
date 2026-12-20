/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.BidegreeShift
public import ReasLib.CategoryTheory.Homology.Homotopy.CochainShift
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies and total complexes

This file records that totalization in the first direction sends homotopies of bicomplex maps to
homotopies.  The construction is stated for arbitrary compatible complex shapes.  It also gives
the comparison between a cochain complex and the total complex of an outer degree-zero single
complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex

noncomputable section

universe v u w₁ w₂ w₁₂

namespace HomologicalComplex₂

namespace Total.Homotopy.First

section General

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I₁₂ : Type w₁₂}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
variable [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
variable {A B : HomologicalComplex₂ C c₁ c₂} [A.HasTotal c₁₂] [B.HasTotal c₁₂]

/-- The component family on total complexes induced by a degree `-1` family in the first
direction of a bicomplex. -/
noncomputable def component
    (h : ∀ i j, A.X i ⟶ B.X j) (k l : I₁₂) :
    (A.total c₁₂).X k ⟶ (B.total c₁₂).X l :=
  A.totalDesc fun i j _ ↦
    ComplexShape.ε₁ c₁ c₂ c₁₂ (c₁.prev i, j) •
      ((h i (c₁.prev i)).f j ≫ B.ιTotalOrZero c₁₂ (c₁.prev i) j l)

end General

section Shift

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {A B : HomologicalComplex₂ C (up ℤ) (up ℤ)}
variable [A.HasTotal (up ℤ)] [B.HasTotal (up ℤ)]

end Shift

end Total.Homotopy.First

namespace ZeroColumn.Single

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The degree-zero column map extracted from a map from the outer degree-zero single complex. -/
noncomputable def toColumn
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (a : (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M ⟶ A) :
    M ⟶ A.X 0 :=
  (singleObjXSelf (up ℤ) 0 M).inv ≫ a.f 0

/-- The degree-zero column map extracted from a map to the outer degree-zero single complex. -/
noncomputable def fromColumn
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) :
    A.X 0 ⟶ M :=
  b.f 0 ≫ (singleObjXSelf (up ℤ) 0 M).hom

/-- The component of the comparison from a total complex to the complex underlying an outer
degree-zero single complex.  It is supported on the zero column. -/
noncomputable def fromTotalComponent
    {M : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)]
    (b : A ⟶ (CochainComplex.singleFunctor (CochainComplex C ℤ) 0).obj M) (n : ℤ) :
    (A.total (up ℤ)).X n ⟶ M.X n :=
  A.totalDesc fun p q h ↦
    if hp : p = 0 then
      (HomologicalComplex₂.XXIsoOfEq C (up ℤ) (up ℤ) A hp (rfl : q = q)).hom ≫
        (fromColumn b).f q ≫
          (M.XIsoOfEq
            (Eq.trans (Int.zero_add q).symm
              (Eq.trans (congrArg (fun p : ℤ ↦ p + q) hp).symm h))).hom
    else
      0

end ZeroColumn.Single

end HomologicalComplex₂
