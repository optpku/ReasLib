/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal.PreservesColimits
public import Mathlib.CategoryTheory.Monoidal.Multifunctor
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal functors on cochain complexes

An additive lax monoidal functor acts termwise on cochain complexes.  This file constructs its
unit and tensor comparison maps explicitly.  The tensor comparison first applies the base
tensorator in every bidegree and then uses the canonical comparison between an additive functor
and totalization.

Invertibility is deliberately kept separate from the comparison data: for unbounded complexes it
depends on the functor preserving the coproducts occurring in each total degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Cochain

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D]
variable (F : C ⥤ D) [F.Additive] [F.Monoidal]

/-- Apply an additive functor termwise to an unbounded cochain complex. -/
abbrev map : CochainComplex C ℤ ⥤ CochainComplex D ℤ :=
  F.mapHomologicalComplex (up ℤ)

/-- The pointwise tensor bicomplex of two cochain complexes. -/
abbrev tensorBicomplex (K L : CochainComplex C ℤ) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  (((curriedTensor C).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L

/-- The pointwise tensor bicomplex after applying `F` to both cochain complexes. -/
abbrev tensorBicomplexMap (K L : CochainComplex C ℤ) :
    HomologicalComplex₂ D (up ℤ) (up ℤ) :=
  (((curriedTensor D).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
    ((map F).obj K)).obj ((map F).obj L)

/-- The termwise image under `F` of the pointwise tensor bicomplex. -/
abbrev mappedTensorBicomplex (K L : CochainComplex C ℤ) :
    HomologicalComplex₂ D (up ℤ) (up ℤ) :=
  (F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).obj (tensorBicomplex K L)

/-- The base tensorator in bidegree `(p, q)`. -/
abbrev pointwiseTensorComponent (K L : CochainComplex C ℤ) (p q : ℤ) :
    (tensorBicomplexMap F K L).toGradedObject ⟨p, q⟩ ⟶
      (mappedTensorBicomplex F K L).toGradedObject ⟨p, q⟩ :=
  LaxMonoidal.μ F (K.X p) (L.X q)

/-- The canonical unit isomorphism for the termwise action of a monoidal additive functor. -/
@[stacks 07A4 "cochain-complex unit isomorphism"]
noncomputable def unitIso :
    HomologicalComplex.tensorUnit D (up ℤ) ≅
      (map F).obj (HomologicalComplex.tensorUnit C (up ℤ)) :=
  (HomologicalComplex.single D (up ℤ) 0).mapIso (Monoidal.εIso F) ≪≫
    ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) 0).app (𝟙_ C)).symm

section Total

variable (K L : CochainComplex C ℤ)
variable [HomologicalComplex.HasTensor K L]
variable [HomologicalComplex.HasTensor
  ((map F).obj K) ((map F).obj L)]
variable [(mappedTensorBicomplex F K L).HasTotal (up ℤ)]

/-- The exact preservation condition needed for the tensor comparison on `K` and `L`: `F`
preserves the coproduct defining every total degree of their pointwise tensor bicomplex. -/
@[stacks 07A4 "tensor-total coproduct preservation"]
abbrev PreservesTensorTotal : Prop :=
  HomologicalComplex₂.Total.Map.Comparison.PreservesTotalDegreeCoproducts
    F (tensorBicomplex K L) (up ℤ)

end Total

section Naturality

variable {K K' L L' : CochainComplex C ℤ}
variable [HomologicalComplex.HasTensor K L] [HomologicalComplex.HasTensor K' L']
variable [HomologicalComplex.HasTensor
  ((map F).obj K) ((map F).obj L)]
variable [HomologicalComplex.HasTensor
  ((map F).obj K') ((map F).obj L')]
variable [(mappedTensorBicomplex F K L).HasTotal (up ℤ)]
variable [(mappedTensorBicomplex F K' L').HasTotal (up ℤ)]

end Naturality

/-- Every termwise image of a pointwise tensor bicomplex admits the unbounded totalization used
by `tensorComparison`.  This condition concerns existence in the target category, not preservation
by `F`. -/
abbrev HasMappedTensorTotals : Prop :=
  ∀ K L : CochainComplex C ℤ, (mappedTensorBicomplex F K L).HasTotal (up ℤ)

section Monoidal

variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [∀ G₁ G₂ : GradedObject ℤ D, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ D,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ D,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ D,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HasMappedTensorTotals F]

section Strong

end Strong

end Monoidal

end CategoryTheory.Functor.Cochain
