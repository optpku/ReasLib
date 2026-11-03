/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.CategoryTheory.Monoidal.Flat.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat opcycles of a termwise-flat complex

@stack 08G0

The reusable owner is the canonical opcycles object.  Raw cokernels of individual differentials
are obtained from the standard opcycles-cokernel isomorphism at source-facing boundaries.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
variable [∀ X : C, PreservesFiniteColimits (tensorRight X)]

end HomologicalComplex
