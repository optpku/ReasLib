/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact

/-!
# Universal exactness and ranges of module maps

This module re-exports the abelian category structure on modules and the characterization
of exactness by equality of the range of the first map and the kernel of the second.
It also re-exports universal exactness for short complexes of modules, which requires
short exactness and injectivity of the first map after tensoring with any module.
-/

@[expose] public section

open CategoryTheory LinearMap

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [CommRing R]

end CategoryTheory.ShortComplex
