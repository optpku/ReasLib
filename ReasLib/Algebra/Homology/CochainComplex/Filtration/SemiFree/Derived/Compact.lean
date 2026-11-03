/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.SemiFree.Derived

@[expose] public section

/-!
# Compact Objects and Semi-Free Filtrations

This leaf records factorization consequences of compactness for semi-free
filtrations and their finite-support subfiltrations.

The coefficients here are an ordinary ring, viewed in degree zero. The finite-support
factorization combines stage factorization with this specialization of Stacks tag 09R2.
The general DG-algebra statement is
`DifferentialGradedModule.Derived.exists_factorization_through_finiteSubfiltration`.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape DerivedCategory

noncomputable section

universe u

namespace CochainComplex

variable {A : Type u} [Ring A]

open SemiFreeFiltration

end CochainComplex
