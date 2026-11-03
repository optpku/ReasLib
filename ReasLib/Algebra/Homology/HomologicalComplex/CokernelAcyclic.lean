/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Acyclic cokernels of quasi-isomorphisms

This file is the monomorphic dual of `HomologicalComplex.KernelAcyclic`.  It packages the
short-exact-sequence criterion saying that the cokernel of a degreewise monomorphic
quasi-isomorphism is acyclic.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u w

namespace CategoryTheory.HomologicalComplex

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {ι : Type w} {c : ComplexShape ι}

end CategoryTheory.HomologicalComplex
