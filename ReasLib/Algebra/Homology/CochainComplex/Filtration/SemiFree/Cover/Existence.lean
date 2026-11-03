/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.SemiFree.Cover
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Existence of Two-Step Semi-Free Covers

This leaf records the universal construction of an elementary cover of a
differential graded module.  The data owner itself is independent of this
construction and lives in `SemiFree.Cover`.
-/

noncomputable section

universe u

namespace CochainComplex.TwoStepSemiFreeCover

variable {A : Type u} [Ring A]

end CochainComplex.TwoStepSemiFreeCover
