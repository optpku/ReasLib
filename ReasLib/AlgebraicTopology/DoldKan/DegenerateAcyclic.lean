/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.DegenerateContractible
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateDecomposition.Canonical
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateDecomposition.Degreewise
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Acyclicity consequences of the Dold--Kan degenerate decomposition

This leaf records the abelian-category and homological consequences of the
normalized-plus-degenerate splitting, independently of any textbook chapter. The constructive
contraction is available separately from `DegenerateContractible`.

@stack 019C
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open HomologicalComplex
open scoped DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace QInfty

end QInfty

namespace degenerateComplex

end degenerateComplex

end AlgebraicTopology.DoldKan

namespace AlgebraicTopology.normalizedMooreComplex.inclusion

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace cokernel

end cokernel

end AlgebraicTopology.normalizedMooreComplex.inclusion
