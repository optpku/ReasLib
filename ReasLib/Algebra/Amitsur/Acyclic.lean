/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Amitsur.Complex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The augmented Amitsur complex and faithful flatness

This module re-exports the augmented Amitsur cochain complex with coefficients
in a module, along with the short-complex formulation of exactness for
homological complexes and the basic theory of faithfully flat modules.
The augmented complex starts with the coefficient module in degree zero,
followed by the tensor powers of the algebra tensored with that module.
-/

@[expose] public section

universe u

namespace Algebra.Amitsur.extended

end Algebra.Amitsur.extended
