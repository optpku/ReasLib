/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/ShortComplex/HomologicalComplex.lean
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-! # Acyclic complexes and vanishing homology -/

@[expose] public section

open CategoryTheory Limits

add_to_stacks 010E HomologicalComplex.ExactAt

add_to_stacks 010Z "(2), the definition" HomologicalComplex.Acyclic

add_to_stacks 0115 "(2), the definition; `Acyclic` is stated for an arbitrary `ComplexShape`, so
the chain- and cochain-complex tags are the same declaration."
  HomologicalComplex.Acyclic

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] {c : ComplexShape ι}

/-- **Stacks 010Z (2) and 0115 (2).** A complex is acyclic exactly when all of its homology
objects vanish. -/
@[stacks 010Z "(2), identified with the Stacks wording",
  stacks 0115 "(2), identified with the Stacks wording"]
lemma acyclic_iff_isZero_homology (K : HomologicalComplex C c) [∀ i, K.HasHomology i] :
    K.Acyclic ↔ ∀ i, IsZero (K.homology i) :=
  (acyclic_iff K).trans (forall_congr' fun i ↦ exactAt_iff_isZero_homology K i)

end HomologicalComplex
