/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits and tensor products of cochain complexes

When the ambient tensor product preserves colimits in each variable, its coproduct-totalized
tensor product on integer cochain complexes does so as well.  This is the generic cocontinuity
input needed by balanced tensor products of DG bimodule objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w w'

namespace CochainComplex.Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
variable [MonoidalCategory (CochainComplex C ℤ)]

section Shape

variable {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C]
variable [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfShape J (tensorRight X)]

end Shape

section Size

variable [HasColimitsOfSize.{w', w} C]
variable [∀ X : C, PreservesColimitsOfSize.{w', w} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{w', w} (tensorRight X)]

end Size

section All

variable [HasColimits C]
variable [∀ X : C, PreservesColimits (tensorLeft X)]
variable [∀ X : C, PreservesColimits (tensorRight X)]

end All

end CochainComplex.Monoidal

end
