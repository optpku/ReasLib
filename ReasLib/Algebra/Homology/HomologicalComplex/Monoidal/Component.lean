/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homogeneous components of monoidal morphisms of complexes

This file extracts the homogeneous maps carried by morphisms out of the tensor product and tensor
unit of homological complexes.  It is the common component-level interface for monoid, module, and
bimodule objects in totalized complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace HomologicalComplex.Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
variable [(curriedTensor C).Additive]
variable [∀ X : C, ((curriedTensor C).obj X).Additive]
variable {I : Type w} [AddMonoid I] [DecidableEq I]
variable {c : ComplexShape I} [c.TensorSigns]

/-- The `(i,j)`-homogeneous component of a morphism out of a tensor product of complexes. -/
@[stacks 0FRF "homogeneous tensor-morphism component"]
noncomputable def tensorHomComponent
    {K L M : HomologicalComplex C c} [K.HasTensor L]
    (f : tensorObj K L ⟶ M) (i j : I) :
    K.X i ⊗ L.X j ⟶ M.X (i + j) :=
  ιTensorObj K L i j (i + j) rfl ≫ f.f (i + j)

/-- The degree-zero component of a morphism out of the tensor-unit complex. -/
@[stacks 0FRF "tensor-unit morphism component"]
noncomputable def unitHomComponent
    {K : HomologicalComplex C c} (f : tensorUnit C c ⟶ K) :
    𝟙_ C ⟶ K.X 0 :=
  (singleObjXSelf c 0 (𝟙_ C)).inv ≫ f.f 0

end HomologicalComplex.Monoidal

end
