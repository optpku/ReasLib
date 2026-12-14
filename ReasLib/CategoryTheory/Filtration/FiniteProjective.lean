/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.RingTheory.Finiteness.Projective
public import ReasLib.CategoryTheory.Filtration.GradedPiece
public import ReasLib.CategoryTheory.Filtration.ZeroObject

/-!
# Filtered finite projective objects

A filtered left module is filtered finite projective when all its associated
graded pieces are finite projective. Graded pieces and the underlying module of
a finite filtered finite-projective object are finite and projective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject DecreasingFilteredObject.Finite

universe u v

namespace CategoryTheory.DecreasingFilteredObject

variable {R : Type u} [Ring R]

/-- A filtered left `R`-module is filtered finite projective when every associated
graded piece is a finite projective `R`-module. -/
class IsFilteredFiniteProjective (P : DecreasingFilteredObject (ModuleCat.{v} R)) : Prop where
  /-- Every graded piece of a filtered finite-projective object is finite projective. -/
  finiteProjective (p : ℤ) : Module.FiniteProjective R (P.gradedPiece p)

namespace Finite

end Finite

end CategoryTheory.DecreasingFilteredObject
