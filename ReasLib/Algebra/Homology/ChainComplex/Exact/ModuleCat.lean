/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.ChainComplex.Exact

/-!
# Function exactness for chain complexes of modules

This leaf supplies the natural-number chain-complex normalization of categorical exactness to
ordinary exactness of the two adjacent underlying linear maps.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe u

namespace HomologicalComplex.ExactAt

variable {R : Type u} [Ring R]

end HomologicalComplex.ExactAt
