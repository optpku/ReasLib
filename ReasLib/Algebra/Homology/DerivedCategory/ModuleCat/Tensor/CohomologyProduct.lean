/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Cohomology
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Braiding
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology products on derived module categories

@stack 068H

This file owns the chain-level cohomology product for module complexes and its transport to an
explicit derived tensor model. The tensor model and monoidal localization comparison remain
visible inputs: no ambient derived monoidal structure is inferred or reconstructed here.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape
open ModuleCat.MonoidalCategory
open scoped DerivedTensorProduct

universe u

namespace CategoryTheory

section

variable {R : Type u} [CommRing R]

open HomologicalComplex

variable [hD : HasDerivedCategory (ModuleCat R)]
variable [MonoidalCategory (DerivedCategory (ModuleCat R))]

end

section

variable {R : Type u} [CommRing R]

end

end CategoryTheory
