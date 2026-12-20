/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Quasi-sections of scheme morphisms

A morphism `X ⟶ S` has a quasi-section if it acquires a section after base change along
some finite surjective morphism `S' ⟶ S`. The predicate `HasQuasiSection` expresses
this by requiring the projection `X ×[S] S' ⟶ S'` to be a split epimorphism.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AlgebraicGeometry

/-- A morphism `f : X ⟶ S` has a quasi-section if some finite surjective `π : S' ⟶ S`
makes the base change `pullback.snd f π` a split epimorphism. -/
def HasQuasiSection {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (S' : Scheme.{u}) (π : S' ⟶ S),
    IsFinite π ∧ Surjective π ∧ IsSplitEpi (pullback.snd f π)

end AlgebraicGeometry
