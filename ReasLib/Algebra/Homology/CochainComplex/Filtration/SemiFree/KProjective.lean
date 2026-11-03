/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.SemiFree
public import ReasLib.Algebra.Homology.DerivedCategory.KProjective
public import ReasLib.Algebra.Homology.HomotopyCategory.KProjective.Characterization
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Projective Consequences of Semi-Free Filtrations

This leaf records the homotopical consequences of a semi-free filtration,
without imposing a chosen resolution on consumers.
-/

open CategoryTheory
open ComplexShape
open HomotopyCategory

noncomputable section

universe u

namespace CochainComplex

variable {A : Type u} [Ring A]

namespace HasSemiFreeFiltration

end HasSemiFreeFiltration

end CochainComplex
