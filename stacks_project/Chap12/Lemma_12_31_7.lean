/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Homology
import StacksCheckRecall

/-!
# Lemma 12.31.7

The source degree-zero comparison is the `n = 0` specialization of the degree-uniform neutral
API.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

/- Lemma 12.31.7: for a sequential inverse system `A` of cochain complexes of abelian groups,
Mittag-Leffler conditions in degrees `-2` and `-1`, together with essential constancy of
`H⁻¹(A)`, make the canonical map `H⁰(lim A) ⟶ lim H⁰(A)` an isomorphism. -/

