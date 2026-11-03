/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.ChainShiftSequence
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.Chain
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology Boundary of a Degreewise Split Chain Short Complex

The explicit chain connecting morphism associated to a degreewise splitting induces the
canonical boundary in the long exact homology sequence.
-/

@[expose] public section

open ComplexShape HomologicalComplex

universe v u

namespace CategoryTheory.ShortComplex.ShortExact

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace DegreewiseSplit.Chain

end DegreewiseSplit.Chain

end

end CategoryTheory.ShortComplex.ShortExact
