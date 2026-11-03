/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Operations
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal

/-!
# Changing the ideal in a quotient complex

An inclusion `I ≤ J` induces the canonical map `K / IK ⟶ K / JK`.  The two quotient complexes
have different quotient-ring scalar structures, so the canonical comparison is owned at their
common scalar-restricted `A`-linear view.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace HomologicalComplex.ModIdeal

variable {A : Type u} [CommRing A]
variable {ι : Type w} {c : ComplexShape ι}

end HomologicalComplex.ModIdeal
