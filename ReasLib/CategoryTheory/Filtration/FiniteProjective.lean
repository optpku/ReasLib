/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.RingTheory.Finiteness.Projective
public import ReasLib.CategoryTheory.Filtration.GradedPiece

/-!
# Filtered finite projective objects

A filtered left module is filtered finite projective when all its associated
graded pieces are finite projective. Graded pieces and the underlying module of
a finite filtered finite-projective object are finite and projective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace CategoryTheory.FilteredObject

variable {R : Type u} [Ring R]

/-- A filtered left `R`-module is filtered finite projective when every associated
graded piece is a finite projective `R`-module. -/
class IsFilteredFiniteProjective (P : FilteredObject (ModuleCat.{v} R) ℤᵒᵖ) : Prop where
  /-- Every graded piece of a filtered finite-projective object is finite projective. -/
  finiteProjective (p : ℤ) : Module.FiniteProjective R ((FilteredObject.gr (C := ModuleCat.{v} R) p).obj P)

end CategoryTheory.FilteredObject
