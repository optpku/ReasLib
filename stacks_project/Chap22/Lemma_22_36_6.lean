/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Compact.KProjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)
variable (hA : A.IsBounded)

/-!
# Lemma 22.36.6 (09RB)

For a bounded DGA, compact derived objects are precisely the essential image of finite graded
K-projective DG-modules.
-/

#check @CochainDGAlgebra.IsBounded

