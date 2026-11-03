/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.MorphismRepresentative
import StacksCheckRecall

/-!
# Lemma 15.85.4

The four source clauses are owned by
`CategoryTheory.DerivedCategory.TwoTermMorphism`: localization is fully faithful on the indicated
bounded complexes, the two-term `Ext¹` vanishing criterion is a degree-zero homotopy condition,
and derived morphisms admit representatives with a prescribed degree-`-2` component, unique up
to the displayed two-step homotopy.

@stack 0ALN
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open CochainComplex.HomComplex
open CochainComplex.HomComplex.Cocycle

universe u

