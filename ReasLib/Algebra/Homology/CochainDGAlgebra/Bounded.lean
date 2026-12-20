/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded Cochain Differential Graded Algebras

This leaf owns the intrinsic bounded-support predicate for cochain differential graded algebras.
The bounds concern the graded pieces themselves, rather than only their homology.
-/

@[expose] public section

universe u v

open CategoryTheory.Limits

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- A cochain differential graded algebra is bounded when its graded pieces vanish outside some
finite interval. -/
@[stacks 09RB "bounded cochain differential graded algebras"]
def IsBounded (A : CochainDGAlgebra.{u, v} R) : Prop :=
  CochainComplex.bounded (ModuleCat.{v} R) A.toCochainComplex

end CochainDGAlgebra
