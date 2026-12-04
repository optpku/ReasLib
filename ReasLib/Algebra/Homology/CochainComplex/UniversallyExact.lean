/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact.Range

/-!
# Short complexes and universal exactness

This module re-exports the construction of the short complex formed by the two
differentials adjacent to a degree of a homological complex. Its homology at the
middle term gives the homology of the original complex at that degree.
The module also re-exports universal exactness for short complexes of modules,
which concerns exactness after tensoring with arbitrary modules.
-/

@[expose] public section

open CategoryTheory LinearMap

universe u v

variable {R : Type u} [CommRing R]

namespace HomologicalComplex

end HomologicalComplex
