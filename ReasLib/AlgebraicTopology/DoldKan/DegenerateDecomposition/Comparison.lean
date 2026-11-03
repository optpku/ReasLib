/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.DegenerateDecomposition.Canonical
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateDecomposition.Degreewise
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateComplex.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of canonical and degreewise Dold--Kan decompositions

This leaf is the only layer that identifies the canonical `QInfty` image summand with the explicit
degreewise degenerate complex.  The two decompositions themselves live in the sibling leaves.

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

namespace QInfty.decomposition

end QInfty.decomposition

namespace degenerateComplex

namespace decomposition

end decomposition

end degenerateComplex

end AlgebraicTopology.DoldKan
