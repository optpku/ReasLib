/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ExtAnnihilation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Scalar extension of two-term Ext-annihilation conditions

@stack 0G9H
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace CategoryTheory.TwoTermExtAnnihilation

/- Proof strategy: unpack `hcond` to a free two-term representative, extend it termwise along
`σ`, and apply `IsTwoTermRepresentative.extension_truncGE`.  Map each factorization through the
extended differential and use `Ideal.map` to handle generators of `I'`; the resulting witness and
`two_term_ext1_annihilated_tfae` give the displayed conjunction. -/

end CategoryTheory.TwoTermExtAnnihilation
