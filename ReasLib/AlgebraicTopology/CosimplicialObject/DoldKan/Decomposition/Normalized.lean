/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Quotient
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019I

# Source-facing normalized--degenerate decomposition

This leaf owns the source-facing splitting of the alternating coface complex into the explicit
degenerate and normalized cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A]

section Data

variable [Preadditive A] [HasZeroObject Aᵒᵖ] [HasBinaryCoproducts Aᵒᵖ] [HasImages Aᵒᵖ]
  [HasCokernels (CochainComplex A ℕ)] [HasBinaryBiproducts A]

namespace normalizedCochainComplex

end normalizedCochainComplex

end Data

section QuasiIso

variable [Abelian A]

namespace normalizedCochainComplex

namespace π

end π

end normalizedCochainComplex

end QuasiIso

end CategoryTheory.CosimplicialObject
