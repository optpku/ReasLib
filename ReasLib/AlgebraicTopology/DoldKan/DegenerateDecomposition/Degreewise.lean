/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.DegenerateComplex.Projection
public import ReasLib.AlgebraicTopology.DoldKan.Normalized
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct
public import ReasLib.CategoryTheory.Limits.BinaryBiproduct.Functor
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise normalized--degenerate decomposition

This leaf owns the source-facing decomposition using the explicit degreewise degenerate complex.
The canonical `QInfty` image presentation and its comparison are provided by sibling leaves.

@stack 019A
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace degenerateComplex.decomposition

end degenerateComplex.decomposition

namespace degenerateComplex

namespace decomposition

namespace degenerate.ι

end degenerate.ι

namespace degenerate.ι

end degenerate.ι

namespace inclusion

end inclusion

end decomposition

end degenerateComplex

end AlgebraicTopology.DoldKan
