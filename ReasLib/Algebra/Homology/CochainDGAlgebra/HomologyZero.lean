/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Homology

/-!
# Zeroth Cohomology Algebra of a Cochain DGA

The canonical Mathlib homology object in degree zero inherits the ordinary, generally
noncommutative, algebra structure of cohomology.  Multiplication is constructed from chosen cycle
representatives, while the public cycle-class formula records independence of that choice.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The canonical zeroth cohomology algebra carrier of a cochain DGA. -/
@[stacks 09S8 "zeroth cohomology algebra of a cochain DGA"]
noncomputable abbrev homologyZero (A : CochainDGAlgebra.{u, v} R) : Type v :=
  A.homology 0

namespace Hom

variable {A B C : CochainDGAlgebra.{u, v} R}

end Hom

end CochainDGAlgebra
