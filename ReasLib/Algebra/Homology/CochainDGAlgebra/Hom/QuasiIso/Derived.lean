/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.QuasiIso.Basic
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Equivalences from Quasi-isomorphisms of Cochain DG Algebras

A quasi-isomorphism of cochain differential graded algebras induces an equivalence on the
canonical derived categories of right differential graded modules. The forward functor is
derived extension of scalars and the inverse functor is derived restriction of scalars.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v w

namespace CochainDGAlgebra.Hom.Derived

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

end CochainDGAlgebra.Hom.Derived
