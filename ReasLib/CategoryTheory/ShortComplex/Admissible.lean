/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Admissible Morphisms and Short Exact Sequences

This module defines admissibility relative to a functor which forgets structure: an admissible
monomorphism or epimorphism becomes split after applying that functor.  It also packages the
corresponding notion for short exact sequences.
-/

open CategoryTheory

universe u v w x

section

variable {C : Type u} [Category.{v} C]
variable {Graded : Type w} [Category.{x} Graded]

/-- A morphism is an admissible monomorphism relative to `forgetToGraded` when its image is split
monic. -/
@[stacks 09JT]
abbrev IsAdmissibleMono (forgetToGraded : C ⥤ Graded) {K L : C} (ι : K ⟶ L) : Prop :=
  IsSplitMono (forgetToGraded.map ι)

/-- A morphism is an admissible epimorphism relative to `forgetToGraded` when its image is split
epic. -/
@[stacks 09JT]
abbrev IsAdmissibleEpi (forgetToGraded : C ⥤ Graded) {L M : C} (π : L ⟶ M) : Prop :=
  IsSplitEpi (forgetToGraded.map π)

end

section

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
variable {Graded : Type w} [Category.{x} Graded]

/-- A short exact sequence is admissible relative to `forgetToGraded` when both of its maps are
admissible after forgetting structure. -/
@[stacks 09JT]
class IsAdmissibleShortExact (forgetToGraded : C ⥤ Graded) (S : ShortComplex C) : Prop where
  /-- The sequence is short exact before forgetting structure. -/
  shortExact : S.ShortExact
  /-- Its first map becomes split monic after forgetting structure. -/
  isAdmissibleMono : IsAdmissibleMono forgetToGraded S.f
  /-- Its second map becomes split epic after forgetting structure. -/
  isAdmissibleEpi : IsAdmissibleEpi forgetToGraded S.g

attribute [instance] IsAdmissibleShortExact.isAdmissibleMono
attribute [instance] IsAdmissibleShortExact.isAdmissibleEpi

end
