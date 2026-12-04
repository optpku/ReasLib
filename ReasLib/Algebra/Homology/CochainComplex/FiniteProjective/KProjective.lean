/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective

/-!
# Finite projective cochain complexes and K-projectivity

This module re-exports the predicates for bounded cochain complexes of finitely generated
projective modules and Mathlib's theory of K-projective cochain complexes. A cochain complex is
K-projective if every cochain map from it to an acyclic complex is null-homotopic.
-/

@[expose] public section

universe u

namespace CochainComplex.IsBoundedFiniteProjective

variable {R : Type u} [Ring R]

end CochainComplex.IsBoundedFiniteProjective
