/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.CokernelAcyclic
public import ReasLib.Algebra.Homology.HomologicalComplex.KernelAcyclic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Termwise mono and epi quasi-isomorphisms of cochain complexes

The root owners for acyclic kernels and cokernels are formulated for arbitrary homological
complexes.  This leaf gives the cochain-complex specializations used by lifting arguments and
records the boundary-subobject computation for a termwise monomorphic quasi-isomorphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

end CochainComplex
