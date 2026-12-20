/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.Descent

/-!
# Product Total Complexes

@stack 09J0
@stack 0E1R

The product total of a cohomological double complex is constructed by totalizing the transported
opposite double complex and then returning across the cochain-complex opposite equivalence.  This
representation reuses mathlib's total-complex differential and exposes the canonical comparisons
from the product total to the zeroth row and zeroth column.  Its degreewise product structure is
exposed by the antidiagonal projections `ProductTotal.π` and their extensionality API.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex Opposite
open scoped HomologicalComplex₂

noncomputable section

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ProductTotal

/-- The opposite of a cohomological double complex, viewed as a cochain complex of opposite
cochain complexes. -/
abbrev cochainOp (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    CochainComplex (CochainComplex C ℤ)ᵒᵖ ℤ :=
  (ChainComplex.cochainComplexEquivalence ((CochainComplex C ℤ)ᵒᵖ)).functor.obj K.op

/-- The transported opposite double complex whose coproduct total represents the product total
of `K`. -/
abbrev opBicomplex (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) :
    HomologicalComplex₂ Cᵒᵖ (up ℤ) (up ℤ) :=
  (((CochainComplex.opEquivalence C).functor).mapHomologicalComplex (up ℤ)).obj
    (cochainOp K)

/-- A double complex has a product total when the transported opposite double complex has the
coproduct total used to construct it. This is the objectwise existence hypothesis dual to
`HomologicalComplex₂.HasTotal`. -/
@[stacks 09J0 "objectwise existence of a product total complex"]
abbrev HasTotal (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) : Prop :=
  (opBicomplex K).HasTotal (up ℤ)

/-- The coproduct total in the opposite category that represents the product total of `K`. -/
abbrev op (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [HasTotal K] :
    CochainComplex Cᵒᵖ ℤ :=
  (opBicomplex K).total (up ℤ)

/-- The product total complex of a cohomological double complex. -/
@[stacks 09J0 "product total complex of a double complex"]
abbrev complex (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [HasTotal K] :
    CochainComplex C ℤ :=
  ((CochainComplex.opEquivalence C).inverse.obj (op K)).unop

/-- The projection from degree `p + q` of a product total complex to the `(p,q)` component of the
double complex.  This is dual to `HomologicalComplex₂.ιTotal` and is the canonical entry point for
the degreewise product universal property. -/
@[stacks 09J0 "antidiagonal projection from a product total complex"]
noncomputable def π (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [HasTotal K]
    (p q : ℤ) :
    (complex K).X (p + q) ⟶ (K.X p).X q :=
  ((opBicomplex K).ιTotal (up ℤ) (-p) (-q) (-(p + q))
      ((add_comm (-p) (-q)).trans (neg_add_rev p q).symm)).unop ≫
    (HomologicalComplex₂.XXIsoOfEq C (up ℤ) (up ℤ) K
      (Int.neg_neg p) (Int.neg_neg q)).hom

/-- The antidiagonal projection written at an equal total degree. -/
@[stacks 09J0 "antidiagonal projection at an identified total degree"]
noncomputable def πOfEq (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [HasTotal K]
    (p q : ℤ) {n : ℤ} (h : p + q = n) :
    (complex K).X n ⟶ (K.X p).X q :=
  ((complex K).XIsoOfEq h.symm).hom ≫ π K p q

/-- The functor from cohomological double complexes to their product total complexes. -/
@[stacks 09J0 "product-total functor"]
abbrev functor [HasCountableProducts C] :
    HomologicalComplex₂ C (up ℤ) (up ℤ) ⥤ CochainComplex C ℤ :=
  opOp _ ⋙
    ((HomologicalComplex.opFunctor (CochainComplex C ℤ) (up ℤ)) ⋙
      (ChainComplex.cochainComplexEquivalence ((CochainComplex C ℤ)ᵒᵖ)).functor ⋙
      ((CochainComplex.opEquivalence C).functor).mapHomologicalComplex (up ℤ) ⋙
      HomologicalComplex₂.totalFunctor Cᵒᵖ (up ℤ) (up ℤ) (up ℤ) ⋙
      (CochainComplex.opEquivalence C).inverse).leftOp

/-- The cochain complex in the opposite category canonically associated to a cochain complex. -/
abbrev opComplex (K : CochainComplex C ℤ) : CochainComplex Cᵒᵖ ℤ :=
  (CochainComplex.opEquivalence C).functor.obj (Opposite.op K)

/-- A map from the zeroth column of `A` becomes a map to the zeroth column of the opposite double
complex representing `ProductTotal.complex A`. -/
abbrev ZeroColumn.FromTotal.opMap
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A.zeroColumn ⟶ K) :
    opComplex K ⟶ (opBicomplex A).zeroColumn :=
  (CochainComplex.opEquivalence C).functor.map f.op

/-- The degree-`n` component of the opposite-side comparison from a product total to the zeroth
column. -/
@[stacks 0E1R "product-total zeroth-column comparison component"]
noncomputable def ZeroColumn.FromTotal.opComponent
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)} [HasTotal A]
    (f : A.zeroColumn ⟶ K) (n : ℤ) :
    (opComplex K).X n ⟶ (op A).X n :=
  HomologicalComplex₂.ZeroColumn.ToTotal.component (ZeroColumn.FromTotal.opMap f) n

/-- A map from the zeroth row of `A` becomes a map to the zeroth row of the opposite double
complex representing `ProductTotal.complex A`. -/
abbrev ZeroRow.FromTotal.opMap
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : A.zeroRow ⟶ K) :
    opComplex K ⟶ (opBicomplex A).zeroRow :=
  (CochainComplex.opEquivalence C).functor.map f.op

/-- The degree-`n` component of the opposite-side comparison from a product total to the zeroth
row. -/
@[stacks 0E1R "product-total zeroth-row comparison component"]
noncomputable def ZeroRow.FromTotal.opComponent
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)} [HasTotal A]
    (f : A.zeroRow ⟶ K) (n : ℤ) :
    (opComplex K).X n ⟶ (op A).X n :=
  HomologicalComplex₂.ZeroRow.ToTotal.component (ZeroRow.FromTotal.opMap f) n

/-- A map into the zeroth column of `A` becomes a map out of the zeroth column of the opposite
double complex representing `ProductTotal.complex A`. -/
abbrev ZeroColumn.ToTotal.opMap
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : K ⟶ A.zeroColumn) :
    (opBicomplex A).zeroColumn ⟶ opComplex K :=
  (CochainComplex.opEquivalence C).functor.map f.op

/-- The degree-`n` component of the opposite-side descent from the zeroth column to a product
total. -/
@[stacks 09J0 "zeroth-column product-total descent component"]
noncomputable def ZeroColumn.ToTotal.opComponent
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)} [HasTotal A]
    (f : K ⟶ A.zeroColumn) (n : ℤ) :
    (op A).X n ⟶ (opComplex K).X n :=
  HomologicalComplex₂.ZeroColumn.FromTotal.component (ZeroColumn.ToTotal.opMap f) n

/-- A map into the zeroth row of `A` becomes a map out of the zeroth row of the opposite double
complex representing `ProductTotal.complex A`. -/
abbrev ZeroRow.ToTotal.opMap
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    (f : K ⟶ A.zeroRow) :
    (opBicomplex A).zeroRow ⟶ opComplex K :=
  (CochainComplex.opEquivalence C).functor.map f.op

/-- The degree-`n` component of the opposite-side descent from the zeroth row to a product
total. -/
@[stacks 09J0 "zeroth-row product-total descent component"]
noncomputable def ZeroRow.ToTotal.opComponent
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)} [HasTotal A]
    (f : K ⟶ A.zeroRow) (n : ℤ) :
    (op A).X n ⟶ (opComplex K).X n :=
  HomologicalComplex₂.ZeroRow.FromTotal.component (ZeroRow.ToTotal.opMap f) n

end ProductTotal

end HomologicalComplex₂
