/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Ordered
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion

/-!
# Closed support from the explicit finite ordered Cech complex

Tensor totalization with `OrderedCech.complex f` is specified before localization. Its descent
uses only the localization universal property of the existing derived category. In particular,
this construction does not invoke a general derived-tensor existence certificate.

The forward map to the identity is specified before localization: tensor the ordered Cech
projection to the regular single complex with the input, then apply the tensor left unitor.
The resulting natural transformation descends through the same localization universal property.

The quasi-isomorphism, torsion-cohomology, and adjunction assertions below remain proof debt.
No object, map, or comparison is selected from the adjunction assertion.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology.ClosedSupportModel

variable {A : Type u} [CommRing A]

/-- The existing cochain tensor-unit comparison. Its degree-zero summand uses the actual
module tensor unitor `A ⊗ Kⁿ → Kⁿ`, `a ⊗ x ↦ a • x`. -/
def tensorUnitComplexIso :
    ((curriedTensor (ModuleCat.{u} A)).map₂CochainComplex).obj
      (HomologicalComplex.tensorUnit (ModuleCat.{u} A) (up ℤ)) ≅
        𝟭 (CochainComplex (ModuleCat.{u} A) ℤ) :=
  leftUnitorNatIso (CochainComplex (ModuleCat.{u} A) ℤ)

end CategoryTheory.DerivedCategory.LocalCohomology.ClosedSupportModel
