/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import ReasLib.CategoryTheory.GradedObject.Homology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Filtered quasi-isomorphisms

A morphism of filtered cochain complexes is a filtered quasi-isomorphism when every induced map
on graded-piece complexes is a quasi-isomorphism.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A morphism of filtered cochain complexes is a filtered quasi-isomorphism when every induced
map of graded-piece complexes is a quasi-isomorphism. -/
class IsFilteredQuasiIso {K L : FilteredComplex A} (f : K ⟶ L) : Prop where
  /-- Each associated-graded piece of a filtered quasi-isomorphism is a quasi-isomorphism. -/
  gradedPiece (p : ℤ) : QuasiIso (gradedPieceMap f p)

attribute [instance] IsFilteredQuasiIso.gradedPiece

namespace IsFilteredQuasiIso

end IsFilteredQuasiIso

/-- The morphism property of filtered quasi-isomorphisms on filtered cochain complexes. -/
def quasiIso (A : Type u) [Category.{v} A] [Abelian A] :
    MorphismProperty (FilteredComplex A) :=
  fun _ _ f ↦ IsFilteredQuasiIso f

end CategoryTheory.FilteredComplex
