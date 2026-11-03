/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections.Degree
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/-
Lemma 33.44.10: the global sections of a proper, reduced, connected scheme over a field form a
finite field extension whose degree divides every vector-bundle degree, closed-point residue
degree, and zero-dimensional closed-subscheme degree.
-/

#check
  (AlgebraicGeometry.SchemeOverField.GlobalSections.finrank :
    ∀ {k : Type u} [Field k], AlgebraicGeometry.SchemeOverField k → ℕ)

