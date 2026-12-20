/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul symmetry on homological complexes

@stack 0FP8

The Koszul braiding depends only on a commutative grading monoid and the tensor signs of the
complex shape.  This file owns that general construction; chain and cochain complexes merely
install the corresponding instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace ComplexShape

variable {I : Type*} [AddCommMonoid I] (c : ComplexShape I)
variable [c.TensorSigns] [TotalComplexShapeSymmetry c c c]

/-- A total-complex interchange sign is a braiding sign when it is additive in each degree.
These are exactly the extra sign laws used by the two braided hexagons. -/
@[stacks 0FP8 "braiding signs for homological complexes"]
class BraidingSigns : Prop where
  /-- The interchange sign is multiplicative in the left degree. -/
  sigma_add_left (p q r : I) : σ c c c (p + q) r = σ c c c p r * σ c c c q r
  /-- The interchange sign is multiplicative in the right degree. -/
  sigma_add_right (p q r : I) : σ c c c p (q + r) = σ c c c p q * σ c c c p r

end ComplexShape

namespace HomologicalComplex.Koszul

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Limits.HasZeroObject C]
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
variable {I : Type*} (c : ComplexShape I)

/-- The flipped pointwise tensor bicomplex before totalization. -/
abbrev pointwiseSource (K L : HomologicalComplex C c) :=
  (((curriedTensor C).flip.mapBifunctorHomologicalComplex c c).obj L).obj K

/-- The ordinary pointwise tensor bicomplex before totalization. -/
abbrev pointwiseTarget (K L : HomologicalComplex C c) :=
  (((curriedTensor C).mapBifunctorHomologicalComplex c c).obj L).obj K

/-- The base-category braiding on one entry of the pointwise tensor bicomplex. -/
abbrev pointwiseComponent (K L : HomologicalComplex C c) (q p : I) :
    (pointwiseSource c K L).toGradedObject ⟨q, p⟩ ⟶
      (pointwiseTarget c K L).toGradedObject ⟨q, p⟩ :=
  (((BraidedCategory.curriedBraidingNatIso C).app (K.X p)).app (L.X q)).hom

variable [AddCommMonoid I] [DecidableEq I]
variable [c.TensorSigns] [TotalComplexShapeSymmetry c c c]
variable [∀ G₁ G₂ : GradedObject I C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject I C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject I C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject I C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]

end HomologicalComplex.Koszul

