/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.Exact
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct

/-!
# Exactness of binary biproduct chain complexes

This leaf owns the degreewise exactness consequences of the pointwise binary biproduct
construction.  It is independent of finite-free coordinates and of local-ring hypotheses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex.ExactAt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasBinaryBiproducts C]

end HomologicalComplex.ExactAt
