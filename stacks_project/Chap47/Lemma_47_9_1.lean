/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Cech
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 47.9.1: For a finitely generated ideal, the inclusion of derived modules with
ideal-power-torsion cohomology admits a right adjoint. -/

